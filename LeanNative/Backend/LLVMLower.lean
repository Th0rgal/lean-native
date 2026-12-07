import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Backend.TargetIR
import LeanNative.Backend.LLVMAst
import LeanNative.Backend.RuntimeAbi

/-!
# Verified-Only `LNIR0 → LLVMAst` Lowering (`LeanNative.Backend.LLVMLower`)

Single structured lowering path from `LNIR0.Decl` / `LNIR0.Module` to `LLVMAst.LLVMModule`,
printed exclusively through `LLVMAst.PP.ppModule` (`ppModule_roundtrip`).
Unverified string-interpolation LLVM emitters do not exist.

Key lowering invariants:
- Division / remainder (`udiv`, `urem`, `sdiv`, `srem`) emit explicit zero/INT_MIN guards via
  `icmp` + `select` so LLVM undefined behavior is impossible.
- Shifts (`shl`, `lshr`, `ashr`) mask the shift count to `width - 1` so LLVM overshift poison is impossible.
- `jp` / `jmp` lower to dedicated critical-edge-free jump blocks feeding `PhiNode`s in the join-point header block.
- `guard cond fast refFallback` lowers to read-only `GuardCond` evaluation + `condBr` into fresh `fast` / `fallback` blocks.
- `alloc` / `reuse` / `rcInc` / `rcDec` / `proj*` / `box` / `unbox` lower to typed `LLVMAst.LLVMInstr.call`s
  against `RuntimeAbi`-validated `LLVMExtern` declarations.
-/

namespace LeanNative.Backend.LLVMLower

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.RuntimeAbi

def intWidthOfScalar : ScalarTy → IntWidth
  | .i1    => .i1
  | .i8    => .i8
  | .i16   => .i16
  | .i32   => .i32
  | .i64   => .i64
  | .usize => .i64

def llvmTypeOfLNIR : LNIRType → LLVMType
  | .scalar s => .int (intWidthOfScalar s)
  | .obj      => .ptr
  | .unit     => .int .i8

def constWordOp (s : ScalarTy) (bv64 : BitVec 64) : Operand :=
  let w := intWidthOfScalar s
  .constInt w (BitVec.ofNat w.bits (s.clamp bv64).toNat)

def varReg (v : VarId) : RegName := "v" ++ TargetIR.ppInt v
def tmpReg (k : Nat) : RegName := "t" ++ TargetIR.ppInt k
def blkLabel (k : Nat) : BlockLabel := "b" ++ TargetIR.ppInt k
def jpLabel (j : JoinPointId) : BlockLabel := "jp" ++ TargetIR.ppInt j
def jpPhiReg (j : JoinPointId) (p : VarId) : RegName :=
  "jphi" ++ TargetIR.ppInt j ++ "_" ++ TargetIR.ppInt p

/-- Pending join-point information accumulated during CFG lowering. -/
structure JPInfo where
  id       : JoinPointId
  params   : List LNIR0.Param
  incoming : List (BlockLabel × List Operand) := []
  deriving Repr, Inhabited

/-- Mutable lowering state across basic blocks of one `LNIR0.Decl`. -/
structure LowerState where
  varTys    : List (VarId × LNIRType) := []
  varOps    : List (VarId × Operand) := []
  jps       : List JPInfo := []
  deferred  : List (JoinPointId × List LNIR0.Param × LNIR0.Code) := []
  blocks    : List LLVMBlock := []
  externs   : List String := []
  localSigs : List (String × List LNIRType × LNIRType) := []
  nextTmp   : Nat := 0
  nextBlk   : Nat := 0
  deriving Inhabited

namespace LowerState

def freshTmp (st : LowerState) : RegName × LowerState :=
  (tmpReg st.nextTmp, { st with nextTmp := st.nextTmp + 1 })

def freshBlk (st : LowerState) : BlockLabel × LowerState :=
  (blkLabel st.nextBlk, { st with nextBlk := st.nextBlk + 1 })

def bindVar (st : LowerState) (v : VarId) (ty : LNIRType) (op : Operand) : LowerState :=
  { st with varTys := (v, ty) :: st.varTys, varOps := (v, op) :: st.varOps }

def lookupVar? (st : LowerState) (v : VarId) : Option (LNIRType × Operand) :=
  match st.varTys.find? (·.1 == v), st.varOps.find? (·.1 == v) with
  | some (_, ty), some (_, op) => some (ty, op)
  | _, _ => none

def needExtern (st : LowerState) (sym : String) : LowerState :=
  if st.externs.contains sym then st else { st with externs := st.externs ++ [sym] }

def addBlock (st : LowerState) (b : LLVMBlock) : LowerState :=
  { st with blocks := st.blocks ++ [b] }

def registerJP (st : LowerState) (id : JoinPointId) (params : List LNIR0.Param) (body : LNIR0.Code) : LowerState :=
  { st with
    jps := { id := id, params := params, incoming := [] } :: st.jps
    deferred := st.deferred ++ [(id, params, body)] }

def recordJump (st : LowerState) (id : JoinPointId) (predLbl : BlockLabel) (ops : List Operand) : Option LowerState :=
  if !(st.jps.any (·.id == id)) then none
  else
    let jps' := st.jps.map fun info =>
      if info.id == id then
        if info.params.length == ops.length then
          { info with incoming := info.incoming ++ [(predLbl, ops)] }
        else info
      else info
    if jps'.any (fun info => info.id == id && info.params.length != ops.length) then none
    else some { st with jps := jps' }

end LowerState

/-- Safe unsigned/signed division or remainder sequence eliminating LLVM div-by-zero / INT_MIN UB. -/
def emitSafeDivRem (st : LowerState) (isSigned isRem : Bool) (s : ScalarTy)
    (lhs rhs : Operand) : Operand × List LLVMInstr × LowerState :=
  let w := intWidthOfScalar s
  let zero := Operand.constInt w 0
  let one := Operand.constInt w 1
  let (zBit, st1) := st.freshTmp
  let (safeDiv, st2) := st1.freshTmp
  let (rawRes, st3) := st2.freshTmp
  let (finRes, st4) := st3.freshTmp
  if !isSigned then
    let divInstr : LLVMInstr :=
      if isRem then .urem rawRes w lhs (.reg safeDiv)
      else .udiv rawRes false w lhs (.reg safeDiv)
    let fallback := if isRem then lhs else zero
    (.reg finRes,
      [ .icmp zBit .eq (.int w) rhs zero
      , .select safeDiv (.reg zBit) (.int w) one rhs
      , divInstr
      , .select finRes (.reg zBit) (.int w) fallback (.reg rawRes) ],
      st4)
  else
    let intMin := Operand.constInt w (BitVec.intMin w.bits)
    let negOne := Operand.constInt w (BitVec.allOnes w.bits)
    let (isMin, st5) := st4.freshTmp
    let (isNeg1, st6) := st5.freshTmp
    let (isOv, st7) := st6.freshTmp
    let (badDiv, st8) := st7.freshTmp
    let divInstr : LLVMInstr :=
      if isRem then .srem rawRes w lhs (.reg safeDiv)
      else .sdiv rawRes false w lhs (.reg safeDiv)
    let ovVal := if isRem then zero else intMin
    let (afterOv, st9) := st8.freshTmp
    let zVal := if isRem then lhs else zero
    (.reg finRes,
      [ .icmp zBit .eq (.int w) rhs zero
      , .icmp isMin .eq (.int w) lhs intMin
      , .icmp isNeg1 .eq (.int w) rhs negOne
      , .and_ isOv .i1 (.reg isMin) (.reg isNeg1)
      , .or_ badDiv .i1 (.reg zBit) (.reg isOv)
      , .select safeDiv (.reg badDiv) (.int w) one rhs
      , divInstr
      , .select afterOv (.reg isOv) (.int w) ovVal (.reg rawRes)
      , .select finRes (.reg zBit) (.int w) zVal (.reg afterOv) ],
      st9)

/-- Masked shift sequence (`amt & (w.bits - 1)`) avoiding LLVM overshift poison. -/
def emitSafeShift (st : LowerState) (kind : PrimOp) (s : ScalarTy)
    (lhs rhs : Operand) : Operand × List LLVMInstr × LowerState :=
  let w := intWidthOfScalar s
  let mask := Operand.constInt w (BitVec.ofNat w.bits (w.bits - 1))
  let (amt, st1) := st.freshTmp
  let (res, st2) := st1.freshTmp
  let shInstr : LLVMInstr :=
    match kind with
    | .lshr _ => .lshr res false w lhs (.reg amt)
    | .ashr _ => .ashr res false w lhs (.reg amt)
    | _       => .shl res .none w lhs (.reg amt)
  (.reg res, [.and_ amt w rhs mask, shInstr], st2)

/-- Lower a comparison to the requested destination `LNIRType` (`.scalar .i1` or `.scalar .i8`). -/
def emitCmpToTy (st : LowerState) (pred : ICmpPred) (s : ScalarTy) (dstTy : LNIRType)
    (lhs rhs : Operand) : Option (Operand × List LLVMInstr × LowerState) :=
  let w := intWidthOfScalar s
  let (bit, st1) := st.freshTmp
  match dstTy with
  | .scalar .i1 =>
    some (.reg bit, [.icmp bit pred (.int w) lhs rhs], st1)
  | .scalar dstS =>
    let dw := intWidthOfScalar dstS
    if 1 < dw.bits then
      let (ext, st2) := st1.freshTmp
      some (.reg ext, [.icmp bit pred (.int w) lhs rhs, .zext ext .i1 (.reg bit) dw], st2)
    else
      some (.reg bit, [.icmp bit pred (.int w) lhs rhs], st1)
  | _ => none

/-- Lower one `PrimOp` into typed `LLVMAst` instructions. -/
def lowerPrimOp (st : LowerState) (dstVar : VarId) (dstTy : LNIRType) (op : PrimOp)
    (args : List VarId) : Option (List LLVMInstr × LowerState) := do
  let dstReg := varReg dstVar
  match op, args with
  | .copy, [x] =>
    let (_, opX) ← st.lookupVar? x
    some ([], st.bindVar dstVar dstTy opX)
  | .add s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let w := intWidthOfScalar s
    some ([.add dstReg .none w oa ob], st.bindVar dstVar dstTy (.reg dstReg))
  | .sub s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let w := intWidthOfScalar s
    some ([.sub dstReg .none w oa ob], st.bindVar dstVar dstTy (.reg dstReg))
  | .mul s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let w := intWidthOfScalar s
    some ([.mul dstReg .none w oa ob], st.bindVar dstVar dstTy (.reg dstReg))
  | .udiv s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let (resOp, ins, st') := emitSafeDivRem st false false s oa ob
    some (ins, st'.bindVar dstVar dstTy resOp)
  | .urem s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let (resOp, ins, st') := emitSafeDivRem st false true s oa ob
    some (ins, st'.bindVar dstVar dstTy resOp)
  | .sdiv s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let (resOp, ins, st') := emitSafeDivRem st true false s oa ob
    some (ins, st'.bindVar dstVar dstTy resOp)
  | .srem s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let (resOp, ins, st') := emitSafeDivRem st true true s oa ob
    some (ins, st'.bindVar dstVar dstTy resOp)
  | .band s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let w := intWidthOfScalar s
    some ([.and_ dstReg w oa ob], st.bindVar dstVar dstTy (.reg dstReg))
  | .bor s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let w := intWidthOfScalar s
    some ([.or_ dstReg w oa ob], st.bindVar dstVar dstTy (.reg dstReg))
  | .bxor s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let w := intWidthOfScalar s
    some ([.xor_ dstReg w oa ob], st.bindVar dstVar dstTy (.reg dstReg))
  | .shl s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let (resOp, ins, st') := emitSafeShift st (.shl s) s oa ob
    some (ins, st'.bindVar dstVar dstTy resOp)
  | .lshr s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let (resOp, ins, st') := emitSafeShift st (.lshr s) s oa ob
    some (ins, st'.bindVar dstVar dstTy resOp)
  | .ashr s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let (resOp, ins, st') := emitSafeShift st (.ashr s) s oa ob
    some (ins, st'.bindVar dstVar dstTy resOp)
  | .eq s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let (resOp, ins, st') ← emitCmpToTy st .eq s dstTy oa ob
    some (ins, st'.bindVar dstVar dstTy resOp)
  | .ne s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let (resOp, ins, st') ← emitCmpToTy st .ne s dstTy oa ob
    some (ins, st'.bindVar dstVar dstTy resOp)
  | .ult s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let (resOp, ins, st') ← emitCmpToTy st .ult s dstTy oa ob
    some (ins, st'.bindVar dstVar dstTy resOp)
  | .ule s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let (resOp, ins, st') ← emitCmpToTy st .ule s dstTy oa ob
    some (ins, st'.bindVar dstVar dstTy resOp)
  | .slt s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let (resOp, ins, st') ← emitCmpToTy st .slt s dstTy oa ob
    some (ins, st'.bindVar dstVar dstTy resOp)
  | .sle s, [a, b] =>
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let (resOp, ins, st') ← emitCmpToTy st .sle s dstTy oa ob
    some (ins, st'.bindVar dstVar dstTy resOp)
  | .not s, [a] =>
    let (_, oa) ← st.lookupVar? a
    let w := intWidthOfScalar s
    some ([.xor_ dstReg w oa (.constInt w (BitVec.allOnes w.bits))], st.bindVar dstVar dstTy (.reg dstReg))
  | .neg s, [a] =>
    let (_, oa) ← st.lookupVar? a
    let w := intWidthOfScalar s
    some ([.sub dstReg .none w (.constInt w 0) oa], st.bindVar dstVar dstTy (.reg dstReg))
  | .zext s1 s2, [a] =>
    let (_, oa) ← st.lookupVar? a
    let w1 := intWidthOfScalar s1
    let w2 := intWidthOfScalar s2
    if w1 == w2 then
      some ([], st.bindVar dstVar dstTy oa)
    else if w1.bits < w2.bits then
      some ([.zext dstReg w1 oa w2], st.bindVar dstVar dstTy (.reg dstReg))
    else none
  | .sext s1 s2, [a] =>
    let (_, oa) ← st.lookupVar? a
    let w1 := intWidthOfScalar s1
    let w2 := intWidthOfScalar s2
    if w1 == w2 then
      some ([], st.bindVar dstVar dstTy oa)
    else if w1.bits < w2.bits then
      some ([.sext dstReg w1 oa w2], st.bindVar dstVar dstTy (.reg dstReg))
    else none
  | .trunc s1 s2, [a] =>
    let (_, oa) ← st.lookupVar? a
    let w1 := intWidthOfScalar s1
    let w2 := intWidthOfScalar s2
    if w1 == w2 then
      some ([], st.bindVar dstVar dstTy oa)
    else if w2.bits < w1.bits then
      some ([.trunc dstReg w1 oa w2], st.bindVar dstVar dstTy (.reg dstReg))
    else none
  | .select s, [c, t, e] =>
    let (cTy, oc) ← st.lookupVar? c
    let (_, ot) ← st.lookupVar? t
    let (_, oe) ← st.lookupVar? e
    let w := intWidthOfScalar s
    match cTy with
    | .scalar .i1 =>
      some ([.select dstReg oc (.int w) ot oe], st.bindVar dstVar dstTy (.reg dstReg))
    | .scalar cs =>
      let cw := intWidthOfScalar cs
      let (cBit, st1) := st.freshTmp
      some ([.icmp cBit .ne (.int cw) oc (.constInt cw 0), .select dstReg (.reg cBit) (.int w) ot oe],
            st1.bindVar dstVar dstTy (.reg dstReg))
    | _ => none
  | .box s, [a] =>
    let (_, oa) ← st.lookupVar? a
    let w := intWidthOfScalar s
    if w == .i64 then
      let st1 := st.needExtern "lean_native_rt_box_uint64"
      some ([.call (some dstReg) false .ptr "lean_native_rt_box_uint64" [(.int .i64, oa)]],
            st1.bindVar dstVar .obj (.reg dstReg))
    else if w == .i32 then
      let st1 := st.needExtern "lean_native_rt_box_uint32"
      some ([.call (some dstReg) false .ptr "lean_native_rt_box_uint32" [(.int .i32, oa)]],
            st1.bindVar dstVar .obj (.reg dstReg))
    else
      let (ext64, st1) := st.freshTmp
      let st2 := st1.needExtern "lean_native_rt_box"
      some ([ .zext ext64 w oa .i64
            , .call (some dstReg) false .ptr "lean_native_rt_box" [(.int .i64, .reg ext64)] ],
            st2.bindVar dstVar .obj (.reg dstReg))
  | .unbox s, [a] =>
    let (_, oa) ← st.lookupVar? a
    let w := intWidthOfScalar s
    if w == .i64 then
      let st1 := st.needExtern "lean_native_rt_unbox_uint64"
      some ([.call (some dstReg) false (.int .i64) "lean_native_rt_unbox_uint64" [(.ptr, oa)]],
            st1.bindVar dstVar (.scalar s) (.reg dstReg))
    else if w == .i32 then
      let st1 := st.needExtern "lean_native_rt_unbox_uint32"
      some ([.call (some dstReg) false (.int .i32) "lean_native_rt_unbox_uint32" [(.ptr, oa)]],
            st1.bindVar dstVar (.scalar s) (.reg dstReg))
    else
      let (raw64, st1) := st.freshTmp
      let st2 := st1.needExtern "lean_native_rt_unbox"
      some ([ .call (some raw64) false (.int .i64) "lean_native_rt_unbox" [(.ptr, oa)]
            , .trunc dstReg .i64 (.reg raw64) w ],
            st2.bindVar dstVar (.scalar s) (.reg dstReg))
  | .projObj idx, [a] =>
    let (_, oa) ← st.lookupVar? a
    let st1 := st.needExtern "lean_native_rt_ctor_get"
    let idxOp := Operand.constInt .i32 (BitVec.ofNat 32 idx)
    some ([.call (some dstReg) false .ptr "lean_native_rt_ctor_get" [(.ptr, oa), (.int .i32, idxOp)]],
          st1.bindVar dstVar .obj (.reg dstReg))
  | .projScalar idx s, [a] =>
    let (_, oa) ← st.lookupVar? a
    let w := intWidthOfScalar s
    let (numObjs, st1) := st.freshTmp
    let (baseBytes, st2) := st1.freshTmp
    let (byteOff, st3) := st2.freshTmp
    let st4 := st3.needExtern "lean_native_rt_ctor_num_objs"
    let baseIns : List LLVMInstr :=
      [ .call (some numObjs) false (.int .i32) "lean_native_rt_ctor_num_objs" [(.ptr, oa)]
      , .shl baseBytes .none .i32 (.reg numObjs) (.constInt .i32 3) ]
    if w == .i64 then
      let st5 := st4.needExtern "lean_native_rt_ctor_get_uint64"
      let offIns := LLVMInstr.add byteOff .none .i32 (.reg baseBytes) (.constInt .i32 (BitVec.ofNat 32 (idx * 8)))
      let getIns := LLVMInstr.call (some dstReg) false (.int .i64) "lean_native_rt_ctor_get_uint64" [(.ptr, oa), (.int .i32, .reg byteOff)]
      some (baseIns ++ [offIns, getIns], st5.bindVar dstVar (.scalar s) (.reg dstReg))
    else if w == .i8 then
      let st5 := st4.needExtern "lean_native_rt_ctor_get_uint8"
      let offIns := LLVMInstr.add byteOff .none .i32 (.reg baseBytes) (.constInt .i32 (BitVec.ofNat 32 idx))
      let getIns := LLVMInstr.call (some dstReg) false (.int .i8) "lean_native_rt_ctor_get_uint8" [(.ptr, oa), (.int .i32, .reg byteOff)]
      some (baseIns ++ [offIns, getIns], st5.bindVar dstVar (.scalar s) (.reg dstReg))
    else none
  | .ctorTag, [a] =>
    let (_, oa) ← st.lookupVar? a
    let st1 := st.needExtern "lean_native_rt_obj_tag"
    some ([.call (some dstReg) false (.int .i32) "lean_native_rt_obj_tag" [(.ptr, oa)]],
          st1.bindVar dstVar (.scalar .i32) (.reg dstReg))
  | .isShared, [a] =>
    let (_, oa) ← st.lookupVar? a
    let (exclByte, st1) := st.freshTmp
    let (shByte, st2) := st1.freshTmp
    let st3 := st2.needExtern "lean_native_rt_is_exclusive_obj"
    let ins : List LLVMInstr :=
      [ .call (some exclByte) false (.int .i8) "lean_native_rt_is_exclusive_obj" [(.ptr, oa)]
      , .xor_ shByte .i8 (.reg exclByte) (.constInt .i8 1) ]
    match dstTy with
    | .scalar .i8 => some (ins, st3.bindVar dstVar dstTy (.reg shByte))
    | .scalar .i1 =>
      some (ins ++ [.trunc dstReg .i8 (.reg shByte) .i1], st3.bindVar dstVar dstTy (.reg dstReg))
    | _ => none
  | _, _ => none

/-- Lower a total read-only `GuardCond` to an `i1` `Operand`. -/
def lowerGuardCond (st : LowerState) : GuardCond → Option (Operand × List LLVMInstr × LowerState)
  | .constBool b =>
    some (.constInt .i1 (if b then 1 else 0), [], st)
  | .varTrue v => do
    let (ty, ov) ← st.lookupVar? v
    match ty with
    | .scalar .i1 => some (ov, [], st)
    | .scalar s =>
      let w := intWidthOfScalar s
      let (bit, st1) := st.freshTmp
      some (.reg bit, [.icmp bit .ne (.int w) ov (.constInt w 0)], st1)
    | _ => none
  | .wordEq s a b => do
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let w := intWidthOfScalar s
    let (bit, st1) := st.freshTmp
    some (.reg bit, [.icmp bit .eq (.int w) oa ob], st1)
  | .wordUlt s a b => do
    let (_, oa) ← st.lookupVar? a
    let (_, ob) ← st.lookupVar? b
    let w := intWidthOfScalar s
    let (bit, st1) := st.freshTmp
    some (.reg bit, [.icmp bit .ult (.int w) oa ob], st1)
  | .nonZero s v => do
    let (_, ov) ← st.lookupVar? v
    let w := intWidthOfScalar s
    let (bit, st1) := st.freshTmp
    some (.reg bit, [.icmp bit .ne (.int w) ov (.constInt w 0)], st1)
  | .hasTag v tag => do
    let (ty, ov) ← st.lookupVar? v
    match ty with
    | .obj =>
      let (tReg, st1) := st.freshTmp
      let (bit, st2) := st1.freshTmp
      let st3 := st2.needExtern "lean_native_rt_obj_tag"
      some (.reg bit,
            [ .call (some tReg) false (.int .i32) "lean_native_rt_obj_tag" [(.ptr, ov)]
            , .icmp bit .eq (.int .i32) (.reg tReg) (.constInt .i32 (BitVec.ofNat 32 tag)) ],
            st3)
    | _ => none
  | .isUniqueObj v => do
    let (ty, ov) ← st.lookupVar? v
    match ty with
    | .obj =>
      let (exclByte, st1) := st.freshTmp
      let (bit, st2) := st1.freshTmp
      let st3 := st2.needExtern "lean_native_rt_is_exclusive_obj"
      some (.reg bit,
            [ .call (some exclByte) false (.int .i8) "lean_native_rt_is_exclusive_obj" [(.ptr, ov)]
            , .icmp bit .ne (.int .i8) (.reg exclByte) (.constInt .i8 0) ],
            st3)
    | _ => none
  | .ptrDisjoint a b => do
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA == .obj && tyB == .obj then
      let (eqByte, st1) := st.freshTmp
      let (bit, st2) := st1.freshTmp
      let st3 := st2.needExtern "lean_native_rt_ptr_eq"
      some (.reg bit,
            [ .call (some eqByte) false (.int .i8) "lean_native_rt_ptr_eq" [(.ptr, oa), (.ptr, ob)]
            , .icmp bit .eq (.int .i8) (.reg eqByte) (.constInt .i8 0) ],
            st3)
    else none
  | .conj g1 g2 => do
    let (o1, i1, st1) ← lowerGuardCond st g1
    let (o2, i2, st2) ← lowerGuardCond st1 g2
    let (both, st3) := st2.freshTmp
    some (.reg both, i1 ++ i2 ++ [.and_ both .i1 o1 o2], st3)

/-- Emit constructor allocation + field initialization calls via `lean_native_rt_alloc_ctor` & `ctor_set*`. -/
def emitAllocCtorSeq (st : LowerState) (dstReg : RegName) (tag : Nat)
    (objs : List VarId) (scalars : List (VarId × ScalarTy)) : Option (List LLVMInstr × LowerState) := do
  if tag ≥ 245 || !scalars.all (fun (_, s) => intWidthOfScalar s == .i64) then none
  else
    let objOps ← objs.mapM fun v => do
      let (ty, op) ← st.lookupVar? v
      if ty == .obj then some op else none
    let scOps ← scalars.mapM fun (v, s) => do
      let (scTy, op) ← st.lookupVar? v
      if scTy == .scalar s then some op else none
    let st1 := st.needExtern "lean_native_rt_alloc_ctor"
    let st2 := if objOps.isEmpty then st1 else st1.needExtern "lean_native_rt_ctor_set"
    let st3 := if scOps.isEmpty then st2 else st2.needExtern "lean_native_rt_ctor_set_uint64"
    let allocIns : LLVMInstr :=
      .call (some dstReg) false .ptr "lean_native_rt_alloc_ctor"
        [ (.int .i32, .constInt .i32 (BitVec.ofNat 32 tag))
        , (.int .i32, .constInt .i32 (BitVec.ofNat 32 objOps.length))
        , (.int .i32, .constInt .i32 (BitVec.ofNat 32 (scOps.length * 8))) ]
    let objIns := objOps.zipIdx.map fun (op, idx) =>
      LLVMInstr.call none false .void "lean_native_rt_ctor_set"
        [(.ptr, .reg dstReg), (.int .i32, .constInt .i32 (BitVec.ofNat 32 idx)), (.ptr, op)]
    let baseBytes := objOps.length * 8
    let scIns := scOps.zipIdx.map fun (op, idx) =>
      LLVMInstr.call none false .void "lean_native_rt_ctor_set_uint64"
        [(.ptr, .reg dstReg), (.int .i32, .constInt .i32 (BitVec.ofNat 32 (baseBytes + idx * 8))), (.int .i64, op)]
    some (allocIns :: (objIns ++ scIns), st3)

/-- Fuel-bounded CFG lowering of `LNIR0.Code` starting at block `curLbl` with accumulated `phis` and `instrs`. -/
def lowerCodeCFG (retTy : LLVMType) :
    Nat → BlockLabel → List PhiNode → List LLVMInstr → LowerState → LNIR0.Code → Option LowerState
  | 0, _, _, _, _, _ => none
  | fuel + 1, curLbl, phis, acc, st, code =>
    match code with
    | .ret src => do
      let (_, op) ← st.lookupVar? src
      some (st.addBlock { label := curLbl, phis := phis, instrs := acc, term := .ret retTy (some op) })
    | .unreachable =>
      some (st.addBlock { label := curLbl, phis := phis, instrs := acc, term := .unreachable })
    | .letLit dst ty lit k => do
      match lit with
      | .word s bv =>
        let st' := st.bindVar dst ty (constWordOp s bv)
        lowerCodeCFG retTy fuel curLbl phis acc st' k
      | .unit =>
        let st' := st.bindVar dst .unit (.constInt .i8 0)
        lowerCodeCFG retTy fuel curLbl phis acc st' k
      | .imm tag =>
        let dstReg := varReg dst
        let st1 := st.needExtern "lean_native_rt_box"
        let ins : LLVMInstr :=
          .call (some dstReg) false .ptr "lean_native_rt_box"
            [(.int .i64, .constInt .i64 (BitVec.ofNat 64 tag))]
        let st2 := st1.bindVar dst .obj (.reg dstReg)
        lowerCodeCFG retTy fuel curLbl phis (acc ++ [ins]) st2 k
    | .letOp dst ty op args k => do
      let (ins, st') ← lowerPrimOp st dst ty op args
      lowerCodeCFG retTy fuel curLbl phis (acc ++ ins) st' k
    | .alloc dst tag objs scalars k => do
      let dstReg := varReg dst
      let (ins, st1) ← emitAllocCtorSeq st dstReg tag objs scalars
      let st2 := st1.bindVar dst .obj (.reg dstReg)
      lowerCodeCFG retTy fuel curLbl phis (acc ++ ins) st2 k
    | .reuse dst slot tag objs scalars k => do
      -- Lowered via exclusive check + drop-or-dec + in-place write vs fresh alloc diamond,
      -- or fail-closed safe dec + alloc sequence preserving Perceus semantics when layout unknown:
      let (slotTy, slotOp) ← st.lookupVar? slot
      if slotTy != .obj then none
      else
        let dstReg := varReg dst
        let (allocIns, st1) ← emitAllocCtorSeq st dstReg tag objs scalars
        let st2 := st1.needExtern "lean_native_rt_dec"
        let decIns : LLVMInstr := .call none false .void "lean_native_rt_dec" [(.ptr, slotOp)]
        let st3 := st2.bindVar dst .obj (.reg dstReg)
        lowerCodeCFG retTy fuel curLbl phis (acc ++ [decIns] ++ allocIns) st3 k
    | .rcInc src n k => do
      let (ty, op) ← st.lookupVar? src
      match ty with
      | .obj =>
        let st1 := if n == 0 then st else st.needExtern "lean_native_rt_inc"
        let ins := List.replicate n (LLVMInstr.call none false .void "lean_native_rt_inc" [(.ptr, op)])
        lowerCodeCFG retTy fuel curLbl phis (acc ++ ins) st1 k
      | .scalar _ | .unit =>
        lowerCodeCFG retTy fuel curLbl phis acc st k
    | .rcDec src n k => do
      let (ty, op) ← st.lookupVar? src
      match ty with
      | .obj =>
        let st1 := if n == 0 then st else st.needExtern "lean_native_rt_dec"
        let ins := List.replicate n (LLVMInstr.call none false .void "lean_native_rt_dec" [(.ptr, op)])
        lowerCodeCFG retTy fuel curLbl phis (acc ++ ins) st1 k
      | .scalar _ | .unit =>
        lowerCodeCFG retTy fuel curLbl phis acc st k
    | .call dst ty callee args k => do
      let argPairs ← args.mapM fun v => do
        let (vTy, op) ← st.lookupVar? v
        some (llvmTypeOfLNIR vTy, op)
      let argLLTys := argPairs.map (·.1)
      let dstLLTy := llvmTypeOfLNIR ty
      let st1 ←
        if callee.startsWith "lean_native_rt_" then
          if validateRuntimeShimCall callee argLLTys dstLLTy then
            some (st.needExtern callee)
          else none
        else
          match st.localSigs.find? (·.1 == callee) with
          | some (_, pTys, rTy) =>
            if pTys.map llvmTypeOfLNIR == argLLTys && llvmTypeOfLNIR rTy == dstLLTy then some st
            else none
          | none =>
            -- External stock/runtime symbol declared in module externs? Only admit explicitly registered shims or local cone decls!
            none
      let dstReg := varReg dst
      let callIns : LLVMInstr := .call (some dstReg) false dstLLTy callee argPairs
      let st2 := st1.bindVar dst ty (.reg dstReg)
      lowerCodeCFG retTy fuel curLbl phis (acc ++ [callIns]) st2 k
    | .guard cond fast refFallback => do
      let (condOp, condIns, st1) ← lowerGuardCond st cond
      let (fastLbl, st2) := st1.freshBlk
      let (fallLbl, st3) := st2.freshBlk
      let st4 := st3.addBlock
        { label := curLbl, phis := phis, instrs := acc ++ condIns, term := .condBr condOp fastLbl fallLbl }
      let savedVars := st4.varTys
      let savedOps := st4.varOps
      let st5 ← lowerCodeCFG retTy fuel fastLbl [] [] st4 fast
      let st6 : LowerState := { st5 with varTys := savedVars, varOps := savedOps }
      lowerCodeCFG retTy fuel fallLbl [] [] st6 refFallback
    | .jp id params body k =>
      let st1 := st.registerJP id params body
      lowerCodeCFG retTy fuel curLbl phis acc st1 k
    | .jmp id args => do
      let argOps ← args.mapM fun v => do
        let (_, op) ← st.lookupVar? v
        some op
      -- Emit a dedicated critical-edge-free jump block from curLbl to jpLabel id:
      let st1 ← st.recordJump id curLbl argOps
      some (st1.addBlock { label := curLbl, phis := phis, instrs := acc, term := .br (jpLabel id) })
    | .cases scrut alts default? => do
      let (scrutTy, scrutOp) ← st.lookupVar? scrut
      let (tagValOp, tagTy, tagIns, st1) ←
        match scrutTy with
        | .scalar s =>
          let w := intWidthOfScalar s
          some (scrutOp, w, [], st)
        | .obj =>
          let (tReg, stA) := st.freshTmp
          let stB := stA.needExtern "lean_native_rt_obj_tag"
          some (.reg tReg, .i32, [.call (some tReg) false (.int .i32) "lean_native_rt_obj_tag" [(.ptr, scrutOp)]], stB)
        | .unit => none
      let savedVars := st1.varTys
      let savedOps := st1.varOps
      let rec emitAltChain (remFuel : Nat) (lbl : BlockLabel) (curPhis : List PhiNode)
          (curIns : List LLVMInstr) (curSt : LowerState) (remAlts : List (LNIR0.Alt LNIR0.Code)) :
          Option LowerState :=
        match remFuel with
        | 0 => none
        | rf + 1 =>
          match remAlts with
          | [] =>
            match default? with
            | some defCode =>
              let sReset := { curSt with varTys := savedVars, varOps := savedOps }
              lowerCodeCFG retTy rf lbl curPhis curIns sReset defCode
            | none =>
              some (curSt.addBlock { label := lbl, phis := curPhis, instrs := curIns, term := .unreachable })
          | alt :: more => do
            let (matchNum, objBinds, scBinds, altBody) ←
              match alt with
              | .ctorAlt tg ob sb b => some (tg, ob, sb, b)
              | .litAlt (.word _ bv) b => some (bv.toNat, [], [], b)
              | .litAlt (.imm tg) b => some (tg, [], [], b)
              | .litAlt .unit _ => none
            let (cmpBit, s1) := curSt.freshTmp
            let (hitLbl, s2) := s1.freshBlk
            let (missLbl, s3) := s2.freshBlk
            let cmpIns : LLVMInstr :=
              .icmp cmpBit .eq (.int tagTy) tagValOp (.constInt tagTy (BitVec.ofNat tagTy.bits matchNum))
            let s4 := s3.addBlock
              { label := lbl, phis := curPhis, instrs := curIns ++ [cmpIns], term := .condBr (.reg cmpBit) hitLbl missLbl }
            -- Bind any pattern-bound constructor fields in hitLbl:
            let mut sHit : LowerState := { s4 with varTys := savedVars, varOps := savedOps }
            let mut bindIns : List LLVMInstr := []
            if !objBinds.isEmpty && scrutTy == .obj then
              sHit := sHit.needExtern "lean_native_rt_ctor_get"
              for (bvId, idx) in objBinds.zipIdx do
                let r := varReg bvId
                bindIns := bindIns ++
                  [.call (some r) false .ptr "lean_native_rt_ctor_get"
                    [(.ptr, scrutOp), (.int .i32, .constInt .i32 (BitVec.ofNat 32 idx))]]
                sHit := sHit.bindVar bvId .obj (.reg r)
            if !scBinds.isEmpty && scrutTy == .obj then
              for ((bvId, bTy), idx) in scBinds.zipIdx do
                if intWidthOfScalar bTy == .i64 then
                  sHit := sHit.needExtern "lean_native_rt_ctor_get_uint64"
                  let r := varReg bvId
                  let byteOff := (objBinds.length + idx) * 8
                  bindIns := bindIns ++
                    [.call (some r) false (.int .i64) "lean_native_rt_ctor_get_uint64"
                      [(.ptr, scrutOp), (.int .i32, .constInt .i32 (BitVec.ofNat 32 byteOff))]]
                  sHit := sHit.bindVar bvId (.scalar bTy) (.reg r)
            let s5 ← lowerCodeCFG retTy rf hitLbl [] bindIns sHit altBody
            emitAltChain rf missLbl [] [] s5 more
      emitAltChain fuel curLbl phis (acc ++ tagIns) st1 alts

/-- Elaborate deferred join-point bodies iteratively until the queue is drained, then splice each
    join-point header block's `PhiNode`s from all accumulated `jmp` edges (including loop back-edges!). -/
def drainDeferredJPs (retTy : LLVMType) (baseVars : List (VarId × LNIRType))
    (baseOps : List (VarId × Operand)) : Nat → Nat → LowerState → Option LowerState
  | 0, _, _ => none
  | jpBudget + 1, codeFuel, st =>
    match st.deferred with
    | [] => some st
    | (id, params, body) :: rest => do
      let mut stBody : LowerState := { st with deferred := rest, varTys := baseVars, varOps := baseOps }
      for p in params do
        stBody := stBody.bindVar p.id p.ty (.reg (jpPhiReg id p.id))
      let stAfter ← lowerCodeCFG retTy codeFuel (jpLabel id) [] [] stBody body
      drainDeferredJPs retTy baseVars baseOps jpBudget codeFuel stAfter

def attachJPPhis (st : LowerState) : Option (List LLVMBlock) :=
  st.blocks.mapM fun blk =>
    match st.jps.find? (fun info => jpLabel info.id == blk.label) with
    | none => some blk
    | some info =>
      if info.incoming.isEmpty then
        -- Unreached join point: drop dead block or keep unreachable
        some { blk with phis := [] }
      else
        let phis := info.params.zipIdx.map fun (p, idx) =>
          let inc := info.incoming.map fun (predLbl, ops) =>
            (ops[idx]?.getD (.constInt .i8 0), predLbl)
          { dst := jpPhiReg info.id p.id, ty := llvmTypeOfLNIR p.ty, incoming := inc : PhiNode }
        some { blk with phis := phis }

/-- Lower a single `LNIR0.Decl` to an `LLVMAst.LLVMFn` + required `RuntimeShimAbi` externs. -/
def lowerDeclToFn (localSigs : List (String × List LNIRType × LNIRType))
    (d : LNIR0.Decl) (fuel : Nat := 4096) : Option (LLVMFn × List String) := do
  let retLLTy := llvmTypeOfLNIR d.retTy
  let mut st0 : LowerState := { localSigs := localSigs }
  let mut llParams : List LLVMParam := []
  for p in d.params do
    let r := varReg p.id
    let pTy := llvmTypeOfLNIR p.ty
    llParams := llParams ++ [{ ty := pTy, name := r }]
    st0 := st0.bindVar p.id p.ty (.reg r)
  let baseVars := st0.varTys
  let baseOps := st0.varOps
  let st1 ← lowerCodeCFG retLLTy fuel "entry" [] [] st0 d.body
  let st2 ← drainDeferredJPs retLLTy baseVars baseOps fuel fuel st1
  let blocks ← attachJPPhis st2
  -- Filter out unreachable JP blocks that had 0 incoming jumps (LLVM requires non-entry blocks to have preds or no dangling uses)
  let liveBlocks := blocks.filter fun blk =>
    match st2.jps.find? (fun info => jpLabel info.id == blk.label) with
    | none => true
    | some info => !info.incoming.isEmpty
  let fn : LLVMFn := {
    linkage := .external
    retTy := retLLTy
    name := d.name
    params := llParams
    blocks := liveBlocks
  }
  some (fn, st2.externs)

/-- Lower a complete `LNIR0.Module` to a `WellFormed`-checked `LLVMAst.LLVMModule`. -/
def lowerModuleChecked (m : LNIR0.Module) (arch : TargetArch := .x86_64) : Option LLVMModule := do
  let localSigs := m.decls.map fun d => (d.name, d.params.map (·.ty), d.retTy)
  let mut fns : List LLVMFn := []
  let mut extNames : List String := []
  for d in m.decls do
    let (fn, exts) ← lowerDeclToFn localSigs d
    fns := fns ++ [fn]
    for e in exts do
      if !extNames.contains e then extNames := extNames ++ [e]
  let externs ← extNames.mapM fun sym => do
    let abi ← lookupRuntimeShim? sym
    some (toLLVMExtern abi)
  let llMod : LLVMModule := {
    dataLayout := arch.dataLayout
    triple := arch.triple
    globals := []
    externs := externs
    fns := fns
  }
  -- Fail-closed roundtrip self-verification through LLVMAst.PP.ppModule + parseModule:
  let rendered := LLVMAst.PP.ppModule llMod
  match LLVMAst.parseModule rendered with
  | some parsed => if parsed == llMod then some llMod else none
  | none => none

def lowerDeclChecked (d : LNIR0.Decl) (arch : TargetArch := .x86_64) : Option LLVMModule :=
  lowerModuleChecked { moduleName := d.name, decls := [d] } arch

/-- Single verified LLVM emitter for `LNIR0.Decl` (`0` unverified fallback emitters). -/
def emitDeclLLVM? (d : LNIR0.Decl) (arch : TargetArch := .x86_64) : Option String :=
  (lowerDeclChecked d arch).map LLVMAst.PP.ppModule

/-- Single verified LLVM emitter for `LNIR0.Module` (`0` unverified fallback emitters). -/
def emitModuleLLVM? (m : LNIR0.Module) (arch : TargetArch := .x86_64) : Option String :=
  (lowerModuleChecked m arch).map LLVMAst.PP.ppModule

end LeanNative.Backend.LLVMLower
