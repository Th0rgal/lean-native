import LeanNative.CUDA.Syntax
import LeanNative.Semantics.Wave2Specs

/-!
# Wave 2 GPU lowering: `LNIR0 -> PTX 8.0` for `map`-shaped loops (`LeanNative.CUDA.MapLower`)

`lowerMapKernel name lanes s` turns one admitted `MapShape` (section `Wave2Map` below) into a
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

/-! ## The accepted `map` shape -/

/-! ## 5. Wave 2 `LNIR0 -> PTX 8.0` `map` lowering: the accepted shape -/

section Wave2Map

open LeanNative.IR
open LeanNative.IR.LNIR0

/-- Element types the Wave 2 CUDA `map` lowering accepts. PTX `add` / `sub` / `mul` on
    `.u32` / `.u64` wrap at the register width exactly as `ScalarTy.clamp` masks an
    `i32` / `i64` `Val.word`, so the lowered lane computes the `evalPrimOp` reference.
    `i1`, `i8`, `i16` and `usize` are rejected: PTX has no 1/8/16-bit `add`, and `usize`
    is a platform-dependent alias this lowering does not commit to. -/
def mapElemOk : ScalarTy → Bool
  | .i32 | .i64 => true
  | _ => false

/-- The `PrimOp`s the Wave 2 CUDA `map` lowering accepts at element type `elem`:
    the wrapping ALU and bitwise operations whose PTX form agrees with `evalPrimOp`.
    Division, remainder, shifts, comparisons, casts, `select`, box/unbox and every
    heap-reading projection are rejected. -/
def mapOpOk (elem : ScalarTy) : PrimOp → Bool
  | .copy => true
  | .add t | .sub t | .mul t | .band t | .bor t | .bxor t => t == elem
  | _ => false

/-- The `map` shape the Wave 2 CUDA lowering accepts. `params` is the lane body's
    parameter list, `body` its `LNIR0` `Code`, `elem` the element type of the input
    and output cells. -/
structure MapShape where
  elem   : ScalarTy
  params : List Param
  body   : Code
  deriving Repr, Inhabited

/-- Lane-body acceptance: a straight-line chain of scalar `letOp`s, each of the element
    type, each with an operation `mapOpOk elem` accepts, each reading only variables
    already bound (parameters or earlier destinations), terminated by `.ret` of a bound
    variable. `letLit`, `alloc`, `reuse`, `rcInc`, `rcDec`, `call`, `cases`, `jp`,
    `jmp`, `guard` and `unreachable` are all rejected. -/
def mapBodyOk (elem : ScalarTy) (bound : List VarId) : Code → Bool
  | .letOp dst (.scalar t) op args k =>
    t == elem && mapOpOk elem op && args.all (fun a => bound.contains a) &&
      mapBodyOk elem (dst :: bound) k
  | .ret src => bound.contains src
  | _ => false

/-- The precise `map` shape this Wave 2 CUDA lowering accepts: an `i32` or `i64`
    element type, exactly one scalar parameter of that type, and a `mapBodyOk` lane
    body. Every other `LNIR0` loop is rejected by `lowerMapKernel = none`. -/
def mapShapeOk (s : MapShape) : Bool :=
  mapElemOk s.elem && s.params.length == 1 &&
    s.params.all (fun p => p.ty == .scalar s.elem) &&
    mapBodyOk s.elem (s.params.map (·.id)) s.body

/-- One past the largest `VarId` a `mapBodyOk` lane body binds, for `.reg` sizing. -/
def mapBodyVars : Code → Nat
  | .letOp dst _ _ _ k => Nat.max (dst + 1) (mapBodyVars k)
  | _ => 0

end Wave2Map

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
  match op, args with
  | .copy, [a] => some (.mov (mapPTXType elem) (laneReg dst) (.reg (laneReg a)))
  | .add t, [a, b] =>
    if t = elem then
      some (.add .none (mapPTXType elem) (laneReg dst) (.reg (laneReg a)) (.reg (laneReg b)))
    else none
  | .sub t, [a, b] =>
    if t = elem then
      some (.sub (mapPTXType elem) (laneReg dst) (.reg (laneReg a)) (.reg (laneReg b)))
    else none
  | .mul t, [a, b] =>
    if t = elem then
      some (.mul .lo (mapPTXType elem) (laneReg dst) (.reg (laneReg a)) (.reg (laneReg b)))
    else none
  | .band t, [a, b] =>
    if t = elem then
      some (.bitAnd (mapBitType elem) (laneReg dst) (.reg (laneReg a)) (.reg (laneReg b)))
    else none
  | .bor t, [a, b] =>
    if t = elem then
      some (.bitOr (mapBitType elem) (laneReg dst) (.reg (laneReg a)) (.reg (laneReg b)))
    else none
  | .bxor t, [a, b] =>
    if t = elem then
      some (.bitXor (mapBitType elem) (laneReg dst) (.reg (laneReg a)) (.reg (laneReg b)))
    else none
  | _, _ => none

/-- Lower the admitted lane body to predicated PTX statements, returning the variable the
    body returns. -/
def lowerLaneBody (elem : ScalarTy) : Code → Option (List PTXStmt × VarId)
  | .letOp dst (.scalar t) op args k =>
    if t ≠ elem then none
    else match lowerLaneOp elem dst op args, lowerLaneBody elem k with
      | some ins, some (rest, src) => some (.instr (some mapLaneGuard) ins :: rest, src)
      | _, _ => none
  | .ret src => some ([], src)
  | _ => none

/-! ### PTX -> `LNIR0` readback (inverse of `lowerLaneOp` / `lowerLaneBody`) -/

/-- A PTX register-name decoder is a left inverse of `laneReg` on lane registers. The
    emitted PTX names lane registers `"%r" ++ toString v`; decoding them needs
    `String.toNat? (toString v) = some v`, which Lean 4.36 core does not provide, so the
    roundtrip theorems take the decoder as a parameter and assume only this property. -/
def IsLaneRegDecoder (dec : String → Option VarId) : Prop :=
  ∀ v, dec (laneReg v) = some v

/-- Read one lowered lane instruction back into the `LNIR0` `letOp` components it denotes:
    destination `VarId`, `PrimOp` and argument `VarId`s. `none` for every instruction shape
    the lane lowering does not emit. -/
def readbackLaneOp (elem : ScalarTy) (dec : String → Option VarId) (ins : PTXInstr) :
    Option (VarId × PrimOp × List VarId) :=
  match ins with
  | .mov t dst (.reg a) =>
    if t = mapPTXType elem then
      match dec dst, dec a with
      | some d, some x => some (d, .copy, [x])
      | _, _ => none
    else none
  | .add _ t dst (.reg a) (.reg b) =>
    if t = mapPTXType elem then
      match dec dst, dec a, dec b with
      | some d, some x, some y => some (d, .add elem, [x, y])
      | _, _, _ => none
    else none
  | .sub t dst (.reg a) (.reg b) =>
    if t = mapPTXType elem then
      match dec dst, dec a, dec b with
      | some d, some x, some y => some (d, .sub elem, [x, y])
      | _, _, _ => none
    else none
  | .mul _ t dst (.reg a) (.reg b) =>
    if t = mapPTXType elem then
      match dec dst, dec a, dec b with
      | some d, some x, some y => some (d, .mul elem, [x, y])
      | _, _, _ => none
    else none
  | .bitAnd t dst (.reg a) (.reg b) =>
    if t = mapBitType elem then
      match dec dst, dec a, dec b with
      | some d, some x, some y => some (d, .band elem, [x, y])
      | _, _, _ => none
    else none
  | .bitOr t dst (.reg a) (.reg b) =>
    if t = mapBitType elem then
      match dec dst, dec a, dec b with
      | some d, some x, some y => some (d, .bor elem, [x, y])
      | _, _, _ => none
    else none
  | .bitXor t dst (.reg a) (.reg b) =>
    if t = mapBitType elem then
      match dec dst, dec a, dec b with
      | some d, some x, some y => some (d, .bxor elem, [x, y])
      | _, _, _ => none
    else none
  | _ => none

/-- Read a lowered lane statement stream back into the `LNIR0` lane body it denotes.
    `src` is the variable `lowerLaneBody` returns: the lowered stream carries the `letOp`
    chain only, and the kernel's `st.global` stores `laneReg src`. -/
def readbackLaneBody (elem : ScalarTy) (dec : String → Option VarId) (src : VarId) :
    List PTXStmt → Option Code
  | [] => some (.ret src)
  | .instr _ ins :: rest =>
    match readbackLaneOp elem dec ins, readbackLaneBody elem dec src rest with
    | some (dst, op, args), some k => some (.letOp dst (.scalar elem) op args k)
    | _, _ => none
  | _ => none

/-- The `LNIR0` lane code a lowered PTX lane stream denotes, with `none` readback mapped to
    `.unreachable` so it can appear in a `Code` position. -/
def laneCode (elem : ScalarTy) (dec : String → Option VarId) (src : VarId) (st : List PTXStmt) :
    Code :=
  (readbackLaneBody elem dec src st).getD .unreachable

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
def lowerMapKernel (name : String) (lanes : Nat) (s : MapShape) : Option PTXKernel :=
  if !mapShapeOk s then none
  else match lowerLaneBody s.elem s.body with
    | none => none
    | some (bodyStmts, src) =>
      let p := s.params.head!
      let ty := mapPTXType s.elem
      some
        { name := name
          params :=
            [ { ty := .u64, name := mapInParam }
            , { ty := .u64, name := mapOutParam }
            , { ty := .u64, name := mapCountParam } ]
          sharedDecls := [{ align := ty.byteWidth, elemTy := ty, name := mapTileSym, count := lanes }]
          regDecls :=
            [ { ty := .u64, prefixName := "%rd", count := 16 }
            , { ty := .pred, prefixName := "%p", count := 2 }
            , { ty := ty, prefixName := "%r", count := Nat.max (mapBodyVars s.body) (p.id + 1) }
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

/-- Concrete decoder for the lane registers the lowering emits: strip the `"%r"` prefix and
    read the remaining decimal digits. `IsLaneRegDecoder laneRegDec` is discharged in
    `LeanNative/CUDA/Proofs.lean`, so the readback roundtrip needs no decoder hypothesis. -/
def laneRegDec (s : String) : Option VarId :=
  match s.toList with
  | '%' :: 'r' :: cs => (String.ofList cs).toNat?
  | _ => none

/-- The `LNIR0` lane bodies the lowering accepts, as an inductive predicate. `Code` itself is a
    nested inductive (through `Alt Code`), so the `OmniEval` agreement below is proved by
    induction on this predicate rather than on `Code`. -/
inductive MapLaneBody : Code → Prop
  | ret (x : VarId) : MapLaneBody (.ret x)
  | letOp (dst : VarId) (s : ScalarTy) (op : PrimOp) (args : List VarId) (k : Code)
      (hk : MapLaneBody k) : MapLaneBody (.letOp dst (.scalar s) op args k)

/-- Total evaluator for the straight-line lane bodies the lowering accepts. -/
def evalLaneCode : Code → VarEnv → Heap → Option Val
  | .ret x, env, _ => env.lookup? x
  | .letOp dst _ op args k, env, h => do
    let argVals ← args.mapM env.lookup?
    let v ← evalPrimOp op argVals h
    evalLaneCode k (env.bind dst v) h
  | _, _, _ => none

/-- The value the read-back of an emitted PTX lane statement stream stores for argument list
    `args`. This is the lane-level meaning of the emitted PTX: it evaluates the `LNIR0` code
    that `readbackLaneBody` recovers from the emitted instructions. -/
def ptxLaneVal (s : MapShape) (dec : String → Option VarId) (st : List PTXStmt) (src : VarId)
    (params : List Param) (args : List Val) (h : Heap) : Option Val := do
  let lane ← readbackLaneBody s.elem dec src st
  let env ← bindParamList params args []
  evalLaneCode lane env h

/-- The guarded `LNIR0` lane code a lowered `map` kernel's lane stream reads back to: the
    read-back lane body under the `tid < n` predicate, with `.unreachable` on the `false`
    branch. -/
def ptxMapLaneCode (s : MapShape) (dec : String → Option VarId) (st : List PTXStmt) (src : VarId)
    (tidVar nVar : VarId) : Code :=
  .guard (.wordUlt .i64 tidVar nVar) (laneCode s.elem dec src st) .unreachable

/-- Admitted lane configurations for the guard-true refinement: `tid` and `n` are bound `i64`
    words and the lane is predicated (`tid < n`). -/
def mapLaneAdmittedLt (tidVar nVar : VarId) : List Addr → VarEnv → Heap → Prop :=
  fun _ env _ => ∃ t n, env.lookup? tidVar = some (.word .i64 t) ∧
    env.lookup? nVar = some (.word .i64 n) ∧
    (ScalarTy.i64.clamp t).ult (ScalarTy.i64.clamp n) = true

/-- The `map` lane candidate **derived from the emitted PTX**: lane `tid` runs the read-back of
    the lowered kernel's lane statement stream on its arguments and writes output lane `tid`,
    predicated on `tid < n`. Unlike `cudaMapLane`, this relation reads the lowered stream. -/
def ptxMapLane (s : MapShape) (dec : String → Option VarId) (st : List PTXStmt) (src : VarId)
    (params : List Param) : (List Val → Option Val) → MapLaunch → Nat → Heap → Option Heap :=
  fun _ L tid h => refLane .map (fun args => ptxLaneVal s dec st src params args h) L tid h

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
