import LeanNative.CUDA.Syntax

/-!
# Wave 2 GPU lowering: `LNIR0 -> PTX 8.0` for `map`-shaped loops (`LeanNative.CUDA.MapLower`)

`lowerMapKernel name lanes s` turns one admitted `MapShape` (`LeanNative.CUDA.Syntax`) into a
PTX 8.0 `.visible .entry` kernel for a workgroup of `lanes` lanes:

```
  ld.param.u64   %rd0, [in_ptr]        -- base of the input cell
  ld.param.u64   %rd1, [out_ptr]       -- base of the output cell
  ld.param.u64   %rd2, [n]             -- number of lanes that produce output
  mov.u64        %rd3, %tid.x          -- lane coordinate
  setp.lt.u64    %p0, %rd3, %rd2       -- the `tid < n` predicate
  @%p0 cvta.to.global.u64 %rd4, %rd0
  @%p0 mul.lo.u64 %rd11, %rd3, <eb>    -- byte offset of the lane's element
  @%p0 add.u64   %rd5, %rd4, %rd11
  @%p0 ld.global.<ty> %r<p>, [%rd5]    -- in[tid]
  @%p0 mov.u64   %rd6, tile            -- shared tile base
  @%p0 add.u64   %rd7, %rd6, %rd11
  @%p0 st.shared.<ty> [%rd7], %r<p>    -- epoch 0: publish slot tid
  bar.sync 0                           -- epoch 0 -> epoch 1
  @%p0 ld.shared.<ty> %rh, [%rd7]      -- epoch 1: own slot
  @%p0 add.u64   %rd8, %rd3, 1
  @%p0 setp.lt.u64 %p1, %rd8, <lanes>
  @%p0 selp.u64   %rd8, %rd8, %rd3, %p1
  @%p0 mul.lo.u64 %rd9, %rd8, <eb>
  @%p0 add.u64   %rd9, %rd6, %rd9
  @%p0 ld.shared.<ty> %rh, [%rd9]      -- epoch 1: halo slot tid + 1 (clamped)
  @%p0 <lane body: one PTX instruction per LNIR0 letOp>
  @%p0 cvta.to.global.u64 %rd10, %rd1
  @%p0 add.u64   %rd10, %rd10, %rd11
  @%p0 st.global.<ty> [%rd10], %r<src> -- out[tid]
  ret
```

Every memory access and every lane-body instruction carries the `@%p0` predicate, the
`tid < n` guard `MapPre` / `KernelPost` require: lanes `n ≤ tid < grid` retire without
touching the output cell. `bar.sync 0` is deliberately unpredicated so every lane of the
workgroup reaches it, which is what `barrierEpochContract` needs.
-/

namespace LeanNative.CUDA

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Semantics.Wave2Specs

/-- PTX type carrying one `map` element: `.u32` for `i32`, `.u64` for `i64`. -/
def mapPTXType (elem : ScalarTy) : PTXType :=
  if elem == .i64 then .u64 else .u32

/-- PTX bit-type of the same width, for `and` / `or` / `xor` (PTX requires a `.b*` type). -/
def mapBitType (elem : ScalarTy) : PTXType :=
  if elem == .i64 then .b64 else .b32

/-- PTX register name of an `LNIR0` lane variable. -/
def laneReg (v : VarId) : String := s!"%r{v}"

/-- Kernel `.param` names of the lowered `map` kernel. -/
def mapInParam : String := "in_ptr"
def mapOutParam : String := "out_ptr"
def mapCountParam : String := "n"

/-- `.shared` symbol of the lowered kernel's workgroup tile. -/
def mapTileSym : String := "tile"

/-- The `@%p0` lane predicate the lowered kernel applies to every access and body step. -/
def mapLaneGuard : PTXPredGuard := { predReg := "%p0", negated := false }

/-- The `@%p1` predicate the lowered kernel uses to clamp the halo slot to the top lane. -/
def mapHaloGuard : PTXPredGuard := { predReg := "%p1", negated := false }

/-- Lower one accepted `LNIR0` `letOp` to its PTX instruction. `none` for every operation
    `mapOpOk` rejects and for every wrong arity, so `lowerMapKernel` is total on rejection. -/
def lowerLaneOp (elem : ScalarTy) (dst : VarId) (op : PrimOp) (args : List VarId) :
    Option PTXInstr :=
  let ty := mapPTXType elem
  let bt := mapBitType elem
  match op, args with
  | .copy, [a] => some (.mov ty (laneReg dst) (.reg (laneReg a)))
  | .add t, [a, b] =>
    if t == elem then some (.add .none ty (laneReg dst) (.reg (laneReg a)) (.reg (laneReg b)))
    else none
  | .sub t, [a, b] =>
    if t == elem then some (.sub ty (laneReg dst) (.reg (laneReg a)) (.reg (laneReg b)))
    else none
  | .mul t, [a, b] =>
    if t == elem then some (.mul .lo ty (laneReg dst) (.reg (laneReg a)) (.reg (laneReg b)))
    else none
  | .band t, [a, b] =>
    if t == elem then some (.bitAnd bt (laneReg dst) (.reg (laneReg a)) (.reg (laneReg b)))
    else none
  | .bor t, [a, b] =>
    if t == elem then some (.bitOr bt (laneReg dst) (.reg (laneReg a)) (.reg (laneReg b)))
    else none
  | .bxor t, [a, b] =>
    if t == elem then some (.bitXor bt (laneReg dst) (.reg (laneReg a)) (.reg (laneReg b)))
    else none
  | _, _ => none

/-- Lower the admitted lane body to predicated PTX statements, returning the variable the
    body returns. -/
def lowerLaneBody (elem : ScalarTy) : Code → Option (List PTXStmt × VarId)
  | .letOp dst (.scalar t) op args k => do
    if t != elem then none
    let ins ← lowerLaneOp elem dst op args
    let (rest, src) ← lowerLaneBody elem k
    pure (.instr (some mapLaneGuard) ins :: rest, src)
  | .ret src => some ([], src)
  | _ => none

/-- The unpredicated prologue: read the three `.param`s and compute the `tid < n` predicate. -/
def mapPrologue : List PTXStmt :=
  [ .instr none (.ldParam .u64 "%rd0" mapInParam)
  , .instr none (.ldParam .u64 "%rd1" mapOutParam)
  , .instr none (.ldParam .u64 "%rd2" mapCountParam)
  , .instr none (.mov .u64 "%rd3" (.sreg .tidX))
  , .instr none (.setp .lt .u64 "%p0" (.reg "%rd3") (.reg "%rd2")) ]

/-- The predicated global load of `in[tid]`. -/
def mapLoadIn (ty : PTXType) (p : VarId) : List PTXStmt :=
  [ .instr (some mapLaneGuard) (.cvtaToGlobal .u64 "%rd4" (.reg "%rd0"))
  , .instr (some mapLaneGuard)
      (.mul .lo .u64 "%rd11" (.reg "%rd3") (.immU64 (BitVec.ofNat 64 ty.byteWidth)))
  , .instr (some mapLaneGuard) (.add .none .u64 "%rd5" (.reg "%rd4") (.reg "%rd11"))
  , .instr (some mapLaneGuard) (.ldGlobal ty (laneReg p) (.regOffset "%rd5" 0)) ]

/-- The two-phase workgroup tile stage: publish slot `tid` in epoch 0, `bar.sync 0`, then
    reload the lane's own slot and the halo slot `tid + 1` (clamped to `tid` on the top lane)
    in epoch 1. -/
def mapTileStage (ty : PTXType) (lanes : Nat) (p : VarId) : List PTXStmt :=
  let g := some mapLaneGuard
  [ .instr g (.mov .u64 "%rd6" (.sym mapTileSym))
  , .instr g (.add .none .u64 "%rd7" (.reg "%rd6") (.reg "%rd11"))
  , .instr g (.stShared ty (.regOffset "%rd7" 0) (.reg (laneReg p)))
  , .instr none (.barSync 0)
  , .instr g (.ldShared ty "%rh" (.regOffset "%rd7" 0))
  , .instr g (.add .none .u64 "%rd8" (.reg "%rd3") (.immU64 1))
  , .instr g (.setp .lt .u64 "%p1" (.reg "%rd8") (.immU64 (BitVec.ofNat 64 lanes)))
  , .instr g (.selp .u64 "%rd8" (.reg "%rd8") (.reg "%rd3") "%p1")
  , .instr g (.mul .lo .u64 "%rd9" (.reg "%rd8") (.immU64 (BitVec.ofNat 64 ty.byteWidth)))
  , .instr g (.add .none .u64 "%rd9" (.reg "%rd6") (.reg "%rd9"))
  , .instr g (.ldShared ty "%rh" (.regOffset "%rd9" 0)) ]

/-- The predicated global store of `out[tid]`. -/
def mapStoreOut (ty : PTXType) (src : VarId) : List PTXStmt :=
  [ .instr (some mapLaneGuard) (.cvtaToGlobal .u64 "%rd10" (.reg "%rd1"))
  , .instr (some mapLaneGuard) (.add .none .u64 "%rd10" (.reg "%rd10") (.reg "%rd11"))
  , .instr (some mapLaneGuard)
      (.stGlobal ty (.regOffset "%rd10" 0) (.reg (laneReg src))) ]

/-- Lower one admitted `MapShape` to a PTX 8.0 `.visible .entry` kernel for a workgroup of
    `lanes` lanes. `none` whenever `mapShapeOk` rejects the shape, so the lowering is total
    and explicit about its domain. -/
def lowerMapKernel (name : String) (lanes : Nat) (s : MapShape) : Option PTXKernel := do
  if !mapShapeOk s then none
  let p := s.params.head!
  let ty := mapPTXType s.elem
  let (bodyStmts, src) ← lowerLaneBody s.elem s.body
  let laneRegs := Nat.max (mapBodyVars s.body) (p.id + 1)
  pure
    { name := name
      params :=
        [ { ty := .u64, name := mapInParam }
        , { ty := .u64, name := mapOutParam }
        , { ty := .u64, name := mapCountParam } ]
      sharedDecls := [{ align := ty.byteWidth, elemTy := ty, name := mapTileSym, count := lanes }]
      regDecls :=
        [ { ty := .u64, prefixName := "%rd", count := 16 }
        , { ty := .pred, prefixName := "%p", count := 2 }
        , { ty := ty, prefixName := "%r", count := laneRegs }
        , { ty := ty, prefixName := "%rh", count := 0 } ]
      body := mapPrologue ++ mapLoadIn ty p.id ++ mapTileStage ty lanes p.id ++ bodyStmts ++
        mapStoreOut ty src ++ [.instr none .ret] }

/-! ### The Wave 2 CUDA candidate relation -/

/-- A lowered `map` kernel is a candidate for the frozen `gpuKernelContract .map` when
    `lowerMapKernel` produced it from an admitted `MapShape`. -/
def isLoweredMapKernel (k : PTXKernel) (lanes : Nat) (s : MapShape) : Prop :=
  lowerMapKernel k.name lanes s = some k

/-- The lane predicate the lowered kernel's `setp.lt.u64 %p0, %rd3, %rd2` computes:
    `%rd3` is `%tid.x` and `%rd2` is the `.param` `n`, so the predicate is `tid < n`.
    `oobPred` is the mutant that compares against `grid` instead of `n`. -/
def cudaLanePred (L : MapLaunch) (tid : Nat) : Bool := tid < L.n

/-- The mutant lane predicate: the `setp.lt` bound replaced by the grid size, so a lane index
    beyond `n` is no longer predicated off. -/
def cudaLanePredOob (L : MapLaunch) (tid : Nat) : Bool := tid < L.grid

/-- The Wave 2 CUDA candidate lane for the frozen `gpuKernelContract .map`: the `Heap`
    transformer the lowered kernel's lane `tid` performs. `pred` is the `@%p0` predicate
    the kernel computes; the body is the single `ld.global` of `in[tid]`, the `LNIR0` lane
    body, and the single `st.global` of `out[tid]`. -/
def cudaMapLane (pred : MapLaunch → Nat → Bool) (f : List Val → Option Val) (L : MapLaunch)
    (tid : Nat) (h : Heap) : Option Heap :=
  if pred L tid then do
    let inO ← h.lookup? L.inAddr
    let outO ← h.lookup? L.outAddr
    let r ← (Stencil.map.args inO.objs tid).bind f
    if tid < outO.objs.length then
      some (h.writeCell L.outAddr { outO with objs := outO.objs.set tid r })
    else none
  else some h

/-- The workgroup scratch trace the lowered kernel's `mapTileStage` issues for a workgroup of
    `lanes` lanes: in epoch 0 lane `t` publishes slot `t`; after `bar.sync 0` (epoch 1) lane
    `t` reloads its own slot and the halo slot `t + 1` (clamped to `t` on the top lane).
    `barrier = false` is the mutant that omits `bar.sync 0`. -/
def cudaTileAccesses (barrier : Bool) (lanes : Nat) : List SharedAccess :=
  (List.range lanes).map (fun t => ⟨t, 0, t, true⟩) ++
  (List.range lanes).map (fun t => ⟨t, if barrier then 1 else 0, t, false⟩) ++
  (List.range lanes).map (fun t =>
    ⟨t, if barrier then 1 else 0, if t + 1 < lanes then t + 1 else t, false⟩)

end LeanNative.CUDA
