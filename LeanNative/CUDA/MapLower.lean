import LeanNative.CUDA.Syntax

/-!
# Wave 2 GPU lowering: `LNIR0 -> PTX 8.0` for `map`-shaped loops (`LeanNative.CUDA.MapLower`)

`lowerMapKernel` turns one admitted `MapShape` (`LeanNative.CUDA.Syntax`) into a PTX 8.0
`.visible .entry` kernel with the shape

```
  ld.param.u64  %rd0, [in_ptr]      -- base of the input cell
  ld.param.u64  %rd1, [out_ptr]     -- base of the output cell
  ld.param.u64  %rd2, [n]           -- number of lanes that produce output
  mov.u64       %rd3, %tid.x        -- lane coordinate
  setp.lt.u64   %p0, %rd3, %rd2     -- the `tid < n` predicate
  @%p0 cvta.to.global.u64 %rd4, %rd0
  @%p0 mul.lo.u64 %rd5, %rd3, <elemBytes>
  @%p0 add.u64   %rd5, %rd4, %rd5
  @%p0 ld.global.<ty> %r<p>, [%rd5]          -- in[tid]
  @%p0 <lane body, one PTX instruction per LNIR0 letOp>
  @%p0 cvta.to.global.u64 %rd6, %rd1
  @%p0 add.u64   %rd6, %rd6, %rd5
  @%p0 st.global.<ty> [%rd6], %r<result>     -- out[tid]
  ret
```

Every memory access and every lane-body instruction carries the `@%p0` predicate, which is
the `tid < n` guard `MapPre` / `KernelPost` require: lanes `n ≤ tid < grid` retire without
touching the output cell.
-/

namespace LeanNative.CUDA

open LeanNative.IR
open LeanNative.IR.LNIR0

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

/-- Lower one admitted `MapShape` to a PTX 8.0 `.visible .entry` kernel. `none` whenever
    `mapShapeOk` rejects the shape, so the lowering is total and explicit about its domain. -/
def lowerMapKernel (name : String) (s : MapShape) : Option PTXKernel := do
  if !mapShapeOk s then none
  let p := s.params.head!
  let ty := mapPTXType s.elem
  let (bodyStmts, src) ← lowerLaneBody s.elem s.body
  let laneRegs := Nat.max (mapBodyVars s.body) (p.id + 1)
  let g := some mapLaneGuard
  let head : List PTXStmt :=
    [ .instr none (.ldParam .u64 "%rd0" mapInParam)
    , .instr none (.ldParam .u64 "%rd1" mapOutParam)
    , .instr none (.ldParam .u64 "%rd2" mapCountParam)
    , .instr none (.mov .u64 "%rd3" (.sreg .tidX))
    , .instr none (.setp .lt .u64 "%p0" (.reg "%rd3") (.reg "%rd2")) ]
  let loadIn : List PTXStmt :=
    [ .instr g (.cvtaToGlobal .u64 "%rd4" (.reg "%rd0"))
    , .instr g (.mul .lo .u64 "%rd5" (.reg "%rd3") (.immU64 (BitVec.ofNat 64 ty.byteWidth)))
    , .instr g (.add .none .u64 "%rd5" (.reg "%rd4") (.reg "%rd5"))
    , .instr g (.ldGlobal ty (laneReg p.id) (.regOffset "%rd5" 0)) ]
  let storeOut : List PTXStmt :=
    [ .instr g (.cvtaToGlobal .u64 "%rd6" (.reg "%rd1"))
    , .instr g (.add .none .u64 "%rd6" (.reg "%rd6") (.reg "%rd5"))
    , .instr g (.stGlobal ty (.regOffset "%rd6" 0) (.reg (laneReg src))) ]
  pure
    { name := name
      params :=
        [ { ty := .u64, name := mapInParam }
        , { ty := .u64, name := mapOutParam }
        , { ty := .u64, name := mapCountParam } ]
      regDecls :=
        [ { ty := .u64, prefixName := "%rd", count := 8 }
        , { ty := .pred, prefixName := "%p", count := 1 }
        , { ty := ty, prefixName := "%r", count := laneRegs } ]
      body := head ++ loadIn ++ bodyStmts ++ storeOut ++ [.instr none .ret] }

/-! ### The Wave 2 CUDA candidate relation -/

/-- A lowered `map` kernel is a candidate for the frozen `gpuKernelContract .map` when
    `lowerMapKernel` produced it from an admitted `MapShape`. `MapLower.lean` states the
    candidate's lane function and `Proofs.lean` discharges the refinement obligations. -/
def isLoweredMapKernel (k : PTXKernel) (s : MapShape) : Prop :=
  lowerMapKernel k.name s = some k

end LeanNative.CUDA
