import LeanNative.CUDA.Syntax
import LeanNative.Semantics.Wave2Specs

/-!
# Wave 2 GPU lowering: `LNIR0 -> PTX 8.0` for `map`-shaped loops (`LeanNative.CUDA.MapLower`)

`lowerMapKernel name s` turns one admitted `MapShape` (section `Wave2Map` below) into a
PTX 8.0 `.visible .entry` kernel, and `lowerMapModule` wraps it in a complete module. The
kernel is launch-agnostic: it reads its coordinates from the special registers, so one kernel
serves every grid and block shape.

```
  ld.param.u64   %rd0, [in_ptr]        -- base of the input cell
  ld.param.u64   %rd1, [out_ptr]       -- base of the output cell
  ld.param.u64   %rd2, [n]             -- number of lanes that produce output
  mov.u32        %idx0, %ctaid.x       -- special registers are .u32
  cvt.u64.u32    %rd3, %idx0
  mov.u32        %idx0, %ntid.x
  cvt.u64.u32    %rd4, %idx0
  mov.u32        %idx0, %tid.x
  cvt.u64.u32    %rd5, %idx0
  mul.lo.u64     %rd6, %rd3, %rd4      -- ctaid.x * ntid.x
  add.u64        %rd7, %rd6, %rd5      -- global lane index gtid
  setp.lt.u64    %p0, %rd7, %rd2       -- the `gtid < n` predicate
  @%p0 cvta.to.global.u64 %rd8, %rd0
  @%p0 mul.lo.u64 %rd9, %rd7, <eb>     -- byte offset of the lane's element
  @%p0 add.u64   %rd10, %rd8, %rd9
  @%p0 ld.global.<ty> %r<p>, [%rd10]   -- in[gtid]
  @%p0 <lane body: one PTX instruction per LNIR0 letOp>
  @%p0 cvta.to.global.u64 %rd11, %rd1
  @%p0 add.u64   %rd12, %rd11, %rd9
  @%p0 st.global.<ty> [%rd12], %r<src> -- out[gtid]
  ret
```

Every access and every lane-body instruction carries the `@%p0` predicate, the `gtid < n`
guard `MapPre` / `KernelPost` require: lanes `n ≤ gtid` retire without touching either cell.
The kernel declares no `.shared` memory and issues no `bar.sync` (`lowerMapKernel_noShared`),
so no lane can store outside a workgroup tile and there is no barrier-divergence hazard.

The emitted text is checked in `LeanNative/CUDA/Proofs.lean` by running it in the repository
PTX evaluator (`LeanNative.CUDA.Eval`). Nothing is read back from the PTX.
-/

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

/-- The `@%p0` lane predicate the lowered kernel applies to every access and body step. -/
def mapLaneGuard : PTXPredGuard := { predReg := "%p0", negated := false }

/-- The `.u32` scratch register the prologue reads each special register into. -/
def mapIdxReg : String := "%idx0"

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

/-! ### The kernel -/

/-- The unpredicated prologue: read the three `.param`s and compute the `gtid < n` predicate.
    The special registers `%ctaid.x` / `%ntid.x` / `%tid.x` are `.u32`, so each is read with
    `mov.u32` into the scratch register `%idx0` and widened with `cvt.u64.u32`. The global lane
    index is `gtid = ctaid.x * ntid.x + tid.x` (`%rd7`), so on a multi-block launch each block
    addresses its own slice of `out` instead of `out[0..blockDim)`. -/
def mapPrologue : List PTXStmt :=
  [ .instr none (.ldParam .u64 "%rd0" mapInParam)
  , .instr none (.ldParam .u64 "%rd1" mapOutParam)
  , .instr none (.ldParam .u64 "%rd2" mapCountParam)
  , .instr none (.mov .u32 mapIdxReg (.sreg .ctaidX))
  , .instr none (.cvt .none .u64 .u32 "%rd3" (.reg mapIdxReg))
  , .instr none (.mov .u32 mapIdxReg (.sreg .ntidX))
  , .instr none (.cvt .none .u64 .u32 "%rd4" (.reg mapIdxReg))
  , .instr none (.mov .u32 mapIdxReg (.sreg .tidX))
  , .instr none (.cvt .none .u64 .u32 "%rd5" (.reg mapIdxReg))
  , .instr none (.mul .lo .u64 "%rd6" (.reg "%rd3") (.reg "%rd4"))
  , .instr none (.add .none .u64 "%rd7" (.reg "%rd6") (.reg "%rd5"))
  , .instr none (.setp .lt .u64 mapLaneGuard.predReg (.reg "%rd7") (.reg "%rd2")) ]

/-- The predicated global load of `in[gtid]`. `%rd9` is the lane's byte offset; the store
    reuses it. -/
def mapLoadIn (ty : PTXType) (p : VarId) : List PTXStmt :=
  [ .instr (some mapLaneGuard) (.cvtaToGlobal .u64 "%rd8" (.reg "%rd0"))
  , .instr (some mapLaneGuard)
      (.mul .lo .u64 "%rd9" (.reg "%rd7") (.immU64 (BitVec.ofNat 64 ty.byteWidth)))
  , .instr (some mapLaneGuard) (.add .none .u64 "%rd10" (.reg "%rd8") (.reg "%rd9"))
  , .instr (some mapLaneGuard) (.ldGlobal ty (laneReg p) (.regOffset "%rd10" 0)) ]

/-- The predicated global store of `out[gtid]`. -/
def mapStoreOut (ty : PTXType) (src : VarId) : List PTXStmt :=
  [ .instr (some mapLaneGuard) (.cvtaToGlobal .u64 "%rd11" (.reg "%rd1"))
  , .instr (some mapLaneGuard) (.add .none .u64 "%rd12" (.reg "%rd11") (.reg "%rd9"))
  , .instr (some mapLaneGuard)
      (.stGlobal ty (.regOffset "%rd12" 0) (.reg (laneReg src))) ]

/-- Lower one admitted `MapShape` to a PTX 8.0 `.visible .entry` kernel. `none` whenever
    `mapShapeOk` rejects the shape, so the lowering is total and explicit about its domain.
    The kernel is exactly the `gtid < n`-predicated load/compute/store of the header above:
    no `.shared` declaration, no `bar.sync`. It does not depend on the launch — the global
    lane index comes from `%ctaid.x`, `%ntid.x` and `%tid.x` at run time — and every lane
    variable has a declared register. -/
def lowerMapKernel (name : String) (s : MapShape) : Option PTXKernel :=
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
          sharedDecls := []
          regDecls :=
            [ { ty := .u64, prefixName := "%rd", count := 13 }
            , { ty := .pred, prefixName := "%p", count := 1 }
            , { ty := ty, prefixName := "%r", count := Nat.max (mapBodyVars s.body) (p.id + 1) }
            , { ty := .u32, prefixName := "%idx", count := 1 } ]
          body := mapPrologue ++ mapLoadIn ty p.id ++ bodyStmts ++
            mapStoreOut ty src ++ [.instr none .ret] }

/-- Wrap a lowered kernel in a complete PTX 8.0 module with 64-bit addressing. The kernel uses
    no instruction newer than `sm_70`, so the module targets `sm_70`; `ptxas` then accepts it
    for `sm_70` and every later architecture (checked by the `ptxas` CI step). -/
def lowerMapModule (name : String) (s : MapShape) : Option PTXModule :=
  (lowerMapKernel name s).map fun k => { target := "sm_70", kernels := [k] }

/-! ### The Wave 2 CUDA candidate relation -/

/-- A lowered `map` kernel is a candidate for the frozen `gpuKernelContract .map` when
    `lowerMapKernel` produced it from an admitted `MapShape`. -/
def isLoweredMapKernel (k : PTXKernel) (s : MapShape) : Prop :=
  lowerMapKernel k.name s = some k

/-- The lane predicate of the lowered kernel: the global lane index (the `gtid` of
    `mapPrologue`, which is `tid.x` on the single-block launches the frozen card uses) is
    below the `.param` `n`. This is the *model* of `setp.lt.u64 %p0, %rd7, %rd2`; the
    instruction itself is executed in `evalMapKernel_frozenWitness` and its mutants. -/
def cudaLanePred (L : MapLaunch) (tid : Nat) : Bool := tid < L.n

/-- The mutant lane predicate: the `setp.lt` bound replaced by the grid size, so a lane index
    beyond `n` is no longer predicated off. -/
def cudaLanePredOob (L : MapLaunch) (tid : Nat) : Bool := tid < L.grid

/-- The Wave 2 CUDA candidate lane for the frozen `gpuKernelContract .map`, as an
    abstract `Heap` transformer: lane `tid` reads `in[tid]`, applies `f` and writes
    `out[tid]`, under the lane predicate `pred`. It models the kernel's load, body and
    store; it is not derived from the emitted PTX. -/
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


/-! ### Shared memory and barriers -/

/-- The instructions that access the `.shared` state space or synchronize the CTA. -/
def isSharedOrSync : PTXInstr → Bool
  | .ldShared _ _ _ | .stShared _ _ _ | .barSync _ => true
  | .atomAdd sp _ _ _ _ | .atomCas sp _ _ _ _ _ =>
      match sp with | .shared => true | _ => false
  | _ => false

/-- Whether a statement list contains a `.shared` access or a `bar.sync`. -/
def hasSharedOrSync : List PTXStmt → Bool
  | [] => false
  | .instr _ ins :: rest => isSharedOrSync ins || hasSharedOrSync rest
  | .label _ :: rest => hasSharedOrSync rest

/-! ### Mutants of the lowered kernel -/

/-- Mutant of a lowered `map` kernel: the global lane index forgets its block offset and is
    the within-block thread index, `gtid = tid.x`. On a launch of more than one block every
    block then addresses `out[0..blockDim)` — the indexing the kernel had when the merge
    steward reviewed it. Only the `%rd7` instruction of `mapPrologue` is rewritten. -/
def dropBlockOffset : List PTXStmt → List PTXStmt
  | .instr none (.add .none .u64 "%rd7" (.reg "%rd6") (.reg "%rd5")) :: rest =>
      .instr none (.mov .u64 "%rd7" (.reg "%rd5")) :: rest
  | stmt :: rest => stmt :: dropBlockOffset rest
  | [] => []

/-- Mutant of a lowered `map` kernel whose lane predicate ignores `n`: the bound of the
    `setp.lt.u64` on the global lane index becomes the constant `bound`. With `bound` equal to
    the lane count of the launch this is `gtid < grid`, the predicate `cudaLanePredOob`
    models, and lanes `n ≤ gtid < bound` write past `n`. -/
def oobGuard (bound : Nat) : List PTXStmt → List PTXStmt
  | .instr none (.setp .lt .u64 "%p0" (.reg "%rd7") (.reg "%rd2")) :: rest =>
      .instr none (.setp .lt .u64 "%p0" (.reg "%rd7") (.immU64 (BitVec.ofNat 64 bound))) :: rest
  | stmt :: rest => stmt :: oobGuard bound rest
  | [] => []

/-! ### Assembler fixtures -/

/-- A lane body that uses every operation the lowering accepts, at element type `t`:
    `copy`, `add`, `sub`, `mul`, `band`, `bor`, `bxor`, each reading earlier results. -/
def mapAllOpsBody (t : ScalarTy) : Code :=
  .letOp 1 (.scalar t) .copy [0] <|
  .letOp 2 (.scalar t) (.add t) [0, 1] <|
  .letOp 3 (.scalar t) (.sub t) [2, 0] <|
  .letOp 4 (.scalar t) (.mul t) [3, 2] <|
  .letOp 5 (.scalar t) (.band t) [4, 1] <|
  .letOp 6 (.scalar t) (.bor t) [5, 3] <|
  .letOp 7 (.scalar t) (.bxor t) [6, 2] <| .ret 7

/-- The all-operations `map` shape at element type `t`. -/
def mapAllOpsShape (t : ScalarTy) : MapShape :=
  { elem := t, params := [{ id := 0, ty := .scalar t }], body := mapAllOpsBody t }

/-- The frozen card's `map` shape: `doubleBody` (`x + x`) on `i32`. -/
def mapDoubleShape : MapShape := { elem := .i32, params := doubleParams, body := doubleBody }

/-- Apply a statement rewrite to every kernel of a module (used to build the mutants). -/
def mapModuleBody (f : List PTXStmt → List PTXStmt) (m : PTXModule) : PTXModule :=
  { m with kernels := m.kernels.map fun k => { k with body := f k.body } }

/-- Every PTX module this PR emits or reasons about, by file stem: the frozen `double` kernel,
    its two mutants, and the all-operations kernels at `i32` and `i64`. CI renders each with
    `ppPTXModule` and requires `ptxas -arch=sm_70` to accept it; this list is the single source,
    so the assembled text is the lowering's output, not a hand-written copy. -/
def mapPTXFixtures : List (String × Option PTXModule) :=
  let double := lowerMapModule "map_double" mapDoubleShape
  [ ("map_double", double)
  , ("map_double_dropBlockOffset", double.map (mapModuleBody dropBlockOffset))
  , ("map_double_oobGuard", double.map (mapModuleBody (oobGuard mapLaunch.grid)))
  , ("map_allops_i32", lowerMapModule "map_allops_i32" (mapAllOpsShape .i32))
  , ("map_allops_i64", lowerMapModule "map_allops_i64" (mapAllOpsShape .i64)) ]

end LeanNative.CUDA
