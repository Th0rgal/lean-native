import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Backend.TargetIR
import LeanNative.Backend.LLVMAst
import LeanNative.Backend.RuntimeAbi
import LeanNative.Backend.LowerFragment

/-!
# Verified-Only `LNIR0 → LLVMAst` Lowering (`LeanNative.Backend.LLVMLower`)

Single structured lowering path from `LNIR0.Decl` / `LNIR0.Module` to `LLVMAst.LLVMModule`,
printed exclusively through `LLVMAst.PP.ppModule` (`ppModule_roundtrip`).
Unverified string-interpolation LLVM emitters do not exist.

Key lowering invariants:
- Division / remainder (`udiv`, `urem`, `sdiv`, `srem`) emit explicit zero/INT_MIN guards (and algebraic
  1-bit signed lowering on `.i1`) so LLVM undefined behavior is impossible across `.i1 .. .i64`.
- Shifts (`shl`, `lshr`, `ashr`) mask the shift count to `width - 1` so LLVM overshift poison is impossible.
- Every SSA definition allocates a monotonically fresh register (`%v<id>_<uid>`), preventing duplicate SSA defs.
- Every `.jp` allocates a fresh `jpUid`, restores lexical `activeJps` across `.guard`/`.cases` branches,
  and elaborates strictly reachable join points (`!incoming.isEmpty`) via a demand-driven worklist.
- Every emitted `lean_native_rt_*` call is validated through `RuntimeAbi.validateRuntimeShimCall`.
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
  | .obj      => .ptr 0
  | .unit     => .int .i8

def constWordOp (s : ScalarTy) (bv64 : BitVec 64) : Operand :=
  let w := intWidthOfScalar s
  .constInt w (BitVec.ofNat w.bits (s.clamp bv64).toNat)

def varReg (v : VarId) (uid : Nat) : RegName :=
  "v" ++ TargetIR.ppInt v ++ "_" ++ TargetIR.ppInt uid
def tmpReg (k : Nat) : RegName := "t" ++ TargetIR.ppInt k
def blkLabel (k : Nat) : BlockLabel := "b" ++ TargetIR.ppInt k
def jpLabel (jpUid : Nat) : BlockLabel := "jp" ++ TargetIR.ppInt jpUid
def jpPhiReg (jpUid : Nat) (p : VarId) : RegName :=
  "jphi" ++ TargetIR.ppInt jpUid ++ "_" ++ TargetIR.ppInt p

def hasNoDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && hasNoDupNat xs

def hasNoDupStr : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && hasNoDupStr xs

/-- Scoped join-point record identified by globally unique `uid` within one `LLVMFn`. -/
structure JPInfo where
  uid          : Nat
  origId       : JoinPointId
  params       : List LNIR0.Param
  body         : LNIR0.Code
  capVars      : List (VarId × LNIRType)
  capOps       : List (VarId × Operand)
  capActiveJps : List (JoinPointId × Nat)
  incoming     : List (BlockLabel × List Operand) := []
  elaborated   : Bool := false
  deriving Inhabited

/-- Mutable lowering state across basic blocks of one `LNIR0.Decl`. -/
structure LowerState where
  varTys    : List (VarId × LNIRType) := []
  varOps    : List (VarId × Operand) := []
  activeJps : List (JoinPointId × Nat) := []
  allJps    : List JPInfo := []
  blocks    : List LLVMBlock := []
  externs   : List String := []
  localSigs : List (String × List LNIRType × LNIRType) := []
  /-- `Module.externSigs`: callees defined outside the module (stock `EmitC` siblings, imported Lean code). -/
  externSigs : List (String × List LNIRType × LNIRType) := []
  nextTmp   : Nat := 0
  nextBlk   : Nat := 0
  nextJpUid : Nat := 0
  deriving Inhabited

namespace LowerState

def freshTmp (st : LowerState) : RegName × LowerState :=
  (tmpReg st.nextTmp, { st with nextTmp := st.nextTmp + 1 })

def freshVarReg (st : LowerState) (v : VarId) : RegName × LowerState :=
  (varReg v st.nextTmp, { st with nextTmp := st.nextTmp + 1 })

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

def registerJP (st : LowerState) (id : JoinPointId) (params : List LNIR0.Param)
    (body : LNIR0.Code) : Option LowerState :=
  if !hasNoDupNat (params.map (·.id)) then none
  else
    let uid := st.nextJpUid
    let nextActive := (id, uid) :: st.activeJps.filter (·.1 != id)
    let info : JPInfo := {
      uid := uid
      origId := id
      params := params
      body := body
      capVars := st.varTys
      capOps := st.varOps
      capActiveJps := nextActive
    }
    some { st with
      activeJps := nextActive
      allJps := st.allJps ++ [info]
      nextJpUid := uid + 1 }

def recordJump (st : LowerState) (id : JoinPointId) (predLbl : BlockLabel)
    (args : List VarId) : Option (BlockLabel × LowerState) := do
  let (_, targetUid) ← st.activeJps.find? (·.1 == id)
  let info ← st.allJps.find? (·.uid == targetUid)
  if info.params.length != args.length then none
  else
    let argOps ← (info.params.zip args).mapM fun (p, v) => do
      let (vTy, op) ← st.lookupVar? v
      if llvmTypeOfLNIR vTy == llvmTypeOfLNIR p.ty then some op else none
    let allJps' := st.allJps.map fun j =>
      if j.uid == targetUid then { j with incoming := j.incoming ++ [(predLbl, argOps)] } else j
    some (jpLabel targetUid, { st with allJps := allJps' })

end LowerState

/-- Validated `lean_native_rt_*` call constructor ensuring every built-in and user shim call matches `RuntimeAbi`. -/
def emitRtCall (st : LowerState) (dst? : Option RegName) (retTy : LLVMType)
    (sym : String) (args : List (LLVMType × Operand)) : Option (LLVMInstr × LowerState) :=
  if validateRuntimeShimCall sym (args.map (·.1)) retTy then
    some (.call dst? retTy sym args, st.needExtern sym)
  else none

/-- Safe unsigned/signed division or remainder sequence eliminating LLVM div-by-zero / INT_MIN UB across `.i1 .. .i64`. -/
def emitSafeDivRem (st : LowerState) (isSigned isRem : Bool) (s : ScalarTy)
    (lhs rhs : Operand) : Operand × List LLVMInstr × LowerState :=
  let w := intWidthOfScalar s
  if isSigned && w == .i1 then
    -- In 1-bit two's complement ({0, -1}), +1 does not exist so `sdiv i1 1, 1` is UB (`INT_MIN / -1`).
    -- Total 1-bit signed truth table: `sdiv i1 a b = a & b`, `srem i1 a b = a & ~b` (zero `sdiv`/`srem` emitted).
    if !isRem then
      let (finRes, st1) := st.freshTmp
      (.reg finRes, [.and_ finRes .i1 lhs rhs], st1)
    else
      let (notRhs, st1) := st.freshTmp
      let (finRes, st2) := st1.freshTmp
      (.reg finRes,
        [ .xor notRhs .i1 rhs (.constInt .i1 1)
        , .and_ finRes .i1 lhs (.reg notRhs) ],
        st2)
  else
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

/-- Lower a comparison to `.scalar .i1` (matching `evalPrimOp` 1-to-1; wider targets use explicit `.zext`). -/
def emitCmpToTy (st : LowerState) (pred : ICmpPred) (s : ScalarTy) (dstTy : LNIRType)
    (lhs rhs : Operand) : Option (Operand × List LLVMInstr × LowerState) :=
  match dstTy with
  | .scalar .i1 =>
    let w := intWidthOfScalar s
    let (bit, st1) := st.freshTmp
    some (.reg bit, [.icmp bit pred (.int w) lhs rhs], st1)
  | _ => none

def ctorGetScalarShim? : ScalarTy → Option (String × IntWidth)
  | .i8    => some ("lean_native_rt_ctor_get_uint8", .i8)
  | .i16   => some ("lean_native_rt_ctor_get_uint16", .i16)
  | .i32   => some ("lean_native_rt_ctor_get_uint32", .i32)
  | .i64   => some ("lean_native_rt_ctor_get_uint64", .i64)
  | .usize => some ("lean_native_rt_ctor_get_uint64", .i64)
  | .i1    => none

def ctorSetScalarShim? : ScalarTy → Option (String × IntWidth)
  | .i8    => some ("lean_native_rt_ctor_set_uint8", .i8)
  | .i16   => some ("lean_native_rt_ctor_set_uint16", .i16)
  | .i32   => some ("lean_native_rt_ctor_set_uint32", .i32)
  | .i64   => some ("lean_native_rt_ctor_set_uint64", .i64)
  | .usize => some ("lean_native_rt_ctor_set_uint64", .i64)
  | .i1    => none

/-- Lower one `PrimOp` into typed `LLVMAst` instructions with strict operand & destination `LNIRType` checks. -/
def lowerPrimOp (st : LowerState) (dstVar : VarId) (dstTy : LNIRType) (op : PrimOp)
    (args : List VarId) : Option (List LLVMInstr × LowerState) := do
  match op, args with
  | .fnAddr sym, [] =>
    if dstTy != .obj then none
    else if st.localSigs.any (·.1 == sym) then some ([], st.bindVar dstVar .obj (.global sym))
    else if st.externSigs.any (·.1 == sym) then
      some ([], (st.needExtern sym).bindVar dstVar .obj (.global sym))
    else none
  | .copy, [x] =>
    let (tyX, opX) ← st.lookupVar? x
    if tyX != dstTy then none
    else some ([], st.bindVar dstVar dstTy opX)
  | .add s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s || dstTy != .scalar s then none
    else
      let (dstReg, st1) := st.freshVarReg dstVar
      let w := intWidthOfScalar s
      some ([.add dstReg .none w oa ob], st1.bindVar dstVar dstTy (.reg dstReg))
  | .sub s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s || dstTy != .scalar s then none
    else
      let (dstReg, st1) := st.freshVarReg dstVar
      let w := intWidthOfScalar s
      some ([.sub dstReg .none w oa ob], st1.bindVar dstVar dstTy (.reg dstReg))
  | .mul s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s || dstTy != .scalar s then none
    else
      let (dstReg, st1) := st.freshVarReg dstVar
      let w := intWidthOfScalar s
      some ([.mul dstReg .none w oa ob], st1.bindVar dstVar dstTy (.reg dstReg))
  | .udiv s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s || dstTy != .scalar s then none
    else
      let (resOp, ins, st') := emitSafeDivRem st false false s oa ob
      some (ins, st'.bindVar dstVar dstTy resOp)
  | .urem s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s || dstTy != .scalar s then none
    else
      let (resOp, ins, st') := emitSafeDivRem st false true s oa ob
      some (ins, st'.bindVar dstVar dstTy resOp)
  | .sdiv s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s || dstTy != .scalar s then none
    else
      let (resOp, ins, st') := emitSafeDivRem st true false s oa ob
      some (ins, st'.bindVar dstVar dstTy resOp)
  | .srem s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s || dstTy != .scalar s then none
    else
      let (resOp, ins, st') := emitSafeDivRem st true true s oa ob
      some (ins, st'.bindVar dstVar dstTy resOp)
  | .band s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s || dstTy != .scalar s then none
    else
      let (dstReg, st1) := st.freshVarReg dstVar
      let w := intWidthOfScalar s
      some ([.and_ dstReg w oa ob], st1.bindVar dstVar dstTy (.reg dstReg))
  | .bor s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s || dstTy != .scalar s then none
    else
      let (dstReg, st1) := st.freshVarReg dstVar
      let w := intWidthOfScalar s
      some ([.or_ dstReg w oa ob], st1.bindVar dstVar dstTy (.reg dstReg))
  | .bxor s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s || dstTy != .scalar s then none
    else
      let (dstReg, st1) := st.freshVarReg dstVar
      let w := intWidthOfScalar s
      some ([.xor dstReg w oa ob], st1.bindVar dstVar dstTy (.reg dstReg))
  | .shl s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s || dstTy != .scalar s then none
    else
      let (resOp, ins, st') := emitSafeShift st (.shl s) s oa ob
      some (ins, st'.bindVar dstVar dstTy resOp)
  | .lshr s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s || dstTy != .scalar s then none
    else
      let (resOp, ins, st') := emitSafeShift st (.lshr s) s oa ob
      some (ins, st'.bindVar dstVar dstTy resOp)
  | .ashr s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s || dstTy != .scalar s then none
    else
      let (resOp, ins, st') := emitSafeShift st (.ashr s) s oa ob
      some (ins, st'.bindVar dstVar dstTy resOp)
  | .eq s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s then none
    else
      let (resOp, ins, st') ← emitCmpToTy st .eq s dstTy oa ob
      some (ins, st'.bindVar dstVar dstTy resOp)
  | .ne s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s then none
    else
      let (resOp, ins, st') ← emitCmpToTy st .ne s dstTy oa ob
      some (ins, st'.bindVar dstVar dstTy resOp)
  | .ult s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s then none
    else
      let (resOp, ins, st') ← emitCmpToTy st .ult s dstTy oa ob
      some (ins, st'.bindVar dstVar dstTy resOp)
  | .ule s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s then none
    else
      let (resOp, ins, st') ← emitCmpToTy st .ule s dstTy oa ob
      some (ins, st'.bindVar dstVar dstTy resOp)
  | .slt s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s then none
    else
      let (resOp, ins, st') ← emitCmpToTy st .slt s dstTy oa ob
      some (ins, st'.bindVar dstVar dstTy resOp)
  | .sle s, [a, b] =>
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s then none
    else
      let (resOp, ins, st') ← emitCmpToTy st .sle s dstTy oa ob
      some (ins, st'.bindVar dstVar dstTy resOp)
  | .not s, [a] =>
    let (tyA, oa) ← st.lookupVar? a
    if tyA != .scalar s || dstTy != .scalar s then none
    else
      let (dstReg, st1) := st.freshVarReg dstVar
      let w := intWidthOfScalar s
      some ([.xor dstReg w oa (.constInt w (BitVec.allOnes w.bits))], st1.bindVar dstVar dstTy (.reg dstReg))
  | .neg s, [a] =>
    let (tyA, oa) ← st.lookupVar? a
    if tyA != .scalar s || dstTy != .scalar s then none
    else
      let (dstReg, st1) := st.freshVarReg dstVar
      let w := intWidthOfScalar s
      some ([.sub dstReg .none w (.constInt w 0) oa], st1.bindVar dstVar dstTy (.reg dstReg))
  | .zext s1 s2, [a] =>
    let (tyA, oa) ← st.lookupVar? a
    if tyA != .scalar s1 || dstTy != .scalar s2 || !(s1.bits ≤ s2.bits) then none
    else
      let w1 := intWidthOfScalar s1
      let w2 := intWidthOfScalar s2
      if w1 == w2 then
        some ([], st.bindVar dstVar dstTy oa)
      else if w1.bits < w2.bits then
        let (dstReg, st1) := st.freshVarReg dstVar
        some ([.zext dstReg w1 oa w2], st1.bindVar dstVar dstTy (.reg dstReg))
      else none
  | .sext s1 s2, [a] =>
    let (tyA, oa) ← st.lookupVar? a
    if tyA != .scalar s1 || dstTy != .scalar s2 || !(s1.bits ≤ s2.bits) then none
    else
      let w1 := intWidthOfScalar s1
      let w2 := intWidthOfScalar s2
      if w1 == w2 then
        some ([], st.bindVar dstVar dstTy oa)
      else if w1.bits < w2.bits then
        let (dstReg, st1) := st.freshVarReg dstVar
        some ([.sext dstReg w1 oa w2], st1.bindVar dstVar dstTy (.reg dstReg))
      else none
  | .trunc s1 s2, [a] =>
    let (tyA, oa) ← st.lookupVar? a
    if tyA != .scalar s1 || dstTy != .scalar s2 || !(s2.bits ≤ s1.bits) then none
    else
      let w1 := intWidthOfScalar s1
      let w2 := intWidthOfScalar s2
      if w1 == w2 then
        some ([], st.bindVar dstVar dstTy oa)
      else if w2.bits < w1.bits then
        let (dstReg, st1) := st.freshVarReg dstVar
        some ([.trunc dstReg w1 oa w2], st1.bindVar dstVar dstTy (.reg dstReg))
      else none
  | .select s, [c, t, e] =>
    let (cTy, oc) ← st.lookupVar? c
    let (tTy, ot) ← st.lookupVar? t
    let (eTy, oe) ← st.lookupVar? e
    if tTy != .scalar s || eTy != .scalar s || dstTy != .scalar s then none
    else
      let w := intWidthOfScalar s
      match cTy with
      | .scalar .i1 =>
        let (dstReg, st1) := st.freshVarReg dstVar
        some ([.select dstReg oc (.int w) ot oe], st1.bindVar dstVar dstTy (.reg dstReg))
      | .scalar cs =>
        let cw := intWidthOfScalar cs
        let (cBit, st1) := st.freshTmp
        let (dstReg, st2) := st1.freshVarReg dstVar
        some ([.icmp cBit .ne (.int cw) oc (.constInt cw 0), .select dstReg (.reg cBit) (.int w) ot oe],
              st2.bindVar dstVar dstTy (.reg dstReg))
      | _ => none
  | .box s, [a] =>
    let (tyA, oa) ← st.lookupVar? a
    if !(s.bits ≤ 32) || tyA != .scalar s || dstTy != .obj then none
    else
      let w := intWidthOfScalar s
      let (dstReg, st1) := st.freshVarReg dstVar
      if w == .i32 then
        let (callIns, st2) ← emitRtCall st1 (some dstReg) (.ptr 0) "lean_native_rt_box_uint32" [(.int .i32, oa)]
        some ([callIns], st2.bindVar dstVar .obj (.reg dstReg))
      else
        let (ext64, st2) := st1.freshTmp
        let (callIns, st3) ← emitRtCall st2 (some dstReg) (.ptr 0) "lean_native_rt_box" [(.int .i64, .reg ext64)]
        some ([.zext ext64 w oa .i64, callIns], st3.bindVar dstVar .obj (.reg dstReg))
  | .unbox s, [a] =>
    let (tyA, oa) ← st.lookupVar? a
    if !(s.bits ≤ 32) || tyA != .obj || dstTy != .scalar s then none
    else
      let w := intWidthOfScalar s
      let (dstReg, st1) := st.freshVarReg dstVar
      if w == .i32 then
        let (callIns, st2) ← emitRtCall st1 (some dstReg) (.int .i32) "lean_native_rt_unbox_uint32" [(.ptr 0, oa)]
        some ([callIns], st2.bindVar dstVar (.scalar s) (.reg dstReg))
      else
        let (raw64, st2) := st1.freshTmp
        let (callIns, st3) ← emitRtCall st2 (some raw64) (.int .i64) "lean_native_rt_unbox" [(.ptr 0, oa)]
        some ([callIns, .trunc dstReg .i64 (.reg raw64) w], st3.bindVar dstVar (.scalar s) (.reg dstReg))
  | .projObj idx, [a] =>
    let (tyA, oa) ← st.lookupVar? a
    if tyA != .obj || dstTy != .obj || idx ≥ 2 ^ 31 then none
    else
      let (dstReg, st1) := st.freshVarReg dstVar
      let idxOp := Operand.constInt .i32 (BitVec.ofNat 32 idx)
      let (callIns, st2) ← emitRtCall st1 (some dstReg) (.ptr 0) "lean_native_rt_ctor_get"
        [(.ptr 0, oa), (.int .i32, idxOp)]
      some ([callIns], st2.bindVar dstVar .obj (.reg dstReg))
  | .projScalar byteOff s, [a] =>
    let (tyA, oa) ← st.lookupVar? a
    if tyA != .obj || dstTy != .scalar s || byteOff ≥ 2 ^ 31 then none
    else do
      let (shimSym, w) ← ctorGetScalarShim? s
      let (dstReg, st1) := st.freshVarReg dstVar
      let offOp := Operand.constInt .i32 (BitVec.ofNat 32 byteOff)
      let (getIns, st2) ← emitRtCall st1 (some dstReg) (.int w) shimSym [(.ptr 0, oa), (.int .i32, offOp)]
      some ([getIns], st2.bindVar dstVar (.scalar s) (.reg dstReg))
  | .ctorTag, [a] =>
    let (tyA, oa) ← st.lookupVar? a
    if tyA != .obj || dstTy != .scalar .i32 then none
    else
      let (dstReg, st1) := st.freshVarReg dstVar
      let (callIns, st2) ← emitRtCall st1 (some dstReg) (.int .i32) "lean_native_rt_obj_tag" [(.ptr 0, oa)]
      some ([callIns], st2.bindVar dstVar (.scalar .i32) (.reg dstReg))
  | .isShared, [a] =>
    let (tyA, oa) ← st.lookupVar? a
    if tyA != .obj || dstTy != .scalar .i8 then none
    else
      let (exclByte, st1) := st.freshTmp
      let (shByte, st2) := st1.freshTmp
      let (callIns, st3) ← emitRtCall st2 (some exclByte) (.int .i8) "lean_native_rt_is_exclusive_obj" [(.ptr 0, oa)]
      let ins : List LLVMInstr := [callIns, .xor shByte .i8 (.reg exclByte) (.constInt .i8 1)]
      some (ins, st3.bindVar dstVar dstTy (.reg shByte))
  | _, _ => none

/-- Lower a read-only `GuardCond` to an `i1` `Operand` with strict operand `LNIRType` checks. -/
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
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s then none
    else
      let w := intWidthOfScalar s
      let (bit, st1) := st.freshTmp
      some (.reg bit, [.icmp bit .eq (.int w) oa ob], st1)
  | .wordUlt s a b => do
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA != .scalar s || tyB != .scalar s then none
    else
      let w := intWidthOfScalar s
      let (bit, st1) := st.freshTmp
      some (.reg bit, [.icmp bit .ult (.int w) oa ob], st1)
  | .nonZero s v => do
    let (tyV, ov) ← st.lookupVar? v
    if tyV != .scalar s then none
    else
      let w := intWidthOfScalar s
      let (bit, st1) := st.freshTmp
      some (.reg bit, [.icmp bit .ne (.int w) ov (.constInt w 0)], st1)
  | .hasTag v tag => do
    if tag ≥ 2 ^ 31 then none
    else
      let (ty, ov) ← st.lookupVar? v
      match ty with
      | .obj =>
        let (tReg, st1) := st.freshTmp
        let (bit, st2) := st1.freshTmp
        let (callIns, st3) ← emitRtCall st2 (some tReg) (.int .i32) "lean_native_rt_obj_tag" [(.ptr 0, ov)]
        some (.reg bit,
              [ callIns
              , .icmp bit .eq (.int .i32) (.reg tReg) (.constInt .i32 (BitVec.ofNat 32 tag)) ],
              st3)
      | _ => none
  | .isUniqueObj v => do
    let (ty, ov) ← st.lookupVar? v
    match ty with
    | .obj =>
      let (exclByte, st1) := st.freshTmp
      let (bit, st2) := st1.freshTmp
      let (callIns, st3) ← emitRtCall st2 (some exclByte) (.int .i8) "lean_native_rt_is_exclusive_obj" [(.ptr 0, ov)]
      some (.reg bit,
            [ callIns
            , .icmp bit .ne (.int .i8) (.reg exclByte) (.constInt .i8 0) ],
            st3)
    | _ => none
  | .ptrDisjoint a b => do
    let (tyA, oa) ← st.lookupVar? a
    let (tyB, ob) ← st.lookupVar? b
    if tyA == .obj && tyB == .obj then
      let (eqByte, st1) := st.freshTmp
      let (bit, st2) := st1.freshTmp
      let (callIns, st3) ← emitRtCall st2 (some eqByte) (.int .i8) "lean_native_rt_ptr_eq"
        [(.ptr 0, oa), (.ptr 0, ob)]
      some (.reg bit,
            [ callIns
            , .icmp bit .eq (.int .i8) (.reg eqByte) (.constInt .i8 0) ],
            st3)
    else none
  | .conj g1 g2 => do
    let (o1, i1, st1) ← lowerGuardCond st g1
    let (o2, i2, st2) ← lowerGuardCond st1 g2
    let (both, st3) := st2.freshTmp
    some (.reg both, i1 ++ i2 ++ [.and_ both .i1 o1 o2], st3)

/-- Emit constructor allocation (or Perceus in-place `reuse_or_alloc_ctor`) + object/scalar field initialization. -/
def emitCtorInitSeq (st : LowerState) (slotOp? : Option Operand) (dstReg : RegName) (tag : Nat)
    (objs : List VarId) (scalars : List (VarId × ScalarTy)) : Option (List LLVMInstr × LowerState) := do
  if tag ≥ 245 then none
  else if objs.length ≥ 256 then none
  else
    let objOps ← objs.mapM fun v => do
      let (ty, op) ← st.lookupVar? v
      if ty == .obj then some op else none
    let scResolved ← scalars.mapM fun (v, s) => do
      let (scTy, op) ← st.lookupVar? v
      let (shimSym, w) ← ctorSetScalarShim? s
      if scTy == .scalar s then some (op, s, shimSym, w) else none
    let totalScalarBytes := scalars.foldl (fun acc (_, s) => acc + s.byteSize) 0
    let (allocIns, st1) ←
      match slotOp? with
      | none =>
        emitRtCall st (some dstReg) (.ptr 0) "lean_native_rt_alloc_ctor"
          [ (.int .i32, .constInt .i32 (BitVec.ofNat 32 tag))
          , (.int .i32, .constInt .i32 (BitVec.ofNat 32 objOps.length))
          , (.int .i32, .constInt .i32 (BitVec.ofNat 32 totalScalarBytes)) ]
      | some slotOp =>
        emitRtCall st (some dstReg) (.ptr 0) "lean_native_rt_reuse_or_alloc_ctor"
          [ (.ptr 0, slotOp)
          , (.int .i32, .constInt .i32 (BitVec.ofNat 32 tag))
          , (.int .i32, .constInt .i32 (BitVec.ofNat 32 objOps.length))
          , (.int .i32, .constInt .i32 (BitVec.ofNat 32 totalScalarBytes)) ]
    let mut curSt := st1
    let mut ins : List LLVMInstr := [allocIns]
    for (op, idx) in objOps.zipIdx do
      let (setIns, stNext) ← emitRtCall curSt none .void "lean_native_rt_ctor_set"
        [(.ptr 0, .reg dstReg), (.int .i32, .constInt .i32 (BitVec.ofNat 32 idx)), (.ptr 0, op)]
      ins := ins ++ [setIns]
      curSt := stNext
    let mut byteCursor := objOps.length * 8
    for (op, s, shimSym, w) in scResolved do
      let (setScIns, stNext) ← emitRtCall curSt none .void shimSym
        [(.ptr 0, .reg dstReg), (.int .i32, .constInt .i32 (BitVec.ofNat 32 byteCursor)), (.int w, op)]
      ins := ins ++ [setScIns]
      byteCursor := byteCursor + s.byteSize
      curSt := stNext
    some (ins, curSt)

/-- Fuel-bounded CFG lowering of `LNIR0.Code` starting at block `curLbl` with accumulated `phis` and `instrs`. -/
def lowerCodeCFG (retTy : LLVMType) :
    Nat → BlockLabel → List PhiNode → List LLVMInstr → LowerState → LNIR0.Code → Option LowerState
  | 0, _, _, _, _, _ => none
  | fuel + 1, curLbl, phis, acc, st, code =>
    match code with
    | .ret src => do
      let (srcTy, op) ← st.lookupVar? src
      if llvmTypeOfLNIR srcTy != retTy then none
      else some (st.addBlock { label := curLbl, phis := phis, body := acc, term := .ret (some (retTy, op)) })
    | .unreachable =>
      some (st.addBlock { label := curLbl, phis := phis, body := acc, term := .unreachable })
    | .letLit dst ty lit k => do
      match lit with
      | .word s bv =>
        if ty != .scalar s then none
        else
          let st' := st.bindVar dst ty (constWordOp s bv)
          lowerCodeCFG retTy fuel curLbl phis acc st' k
      | .unit =>
        if ty != .unit then none
        else
          let st' := st.bindVar dst .unit (.constInt .i8 0)
          lowerCodeCFG retTy fuel curLbl phis acc st' k
      | .imm tag =>
        if ty != .obj || tag ≥ 2 ^ 31 then none
        else
          let (dstReg, st1) := st.freshVarReg dst
          let (ins, st2) ← emitRtCall st1 (some dstReg) (.ptr 0) "lean_native_rt_box"
            [(.int .i64, .constInt .i64 (BitVec.ofNat 64 tag))]
          let st3 := st2.bindVar dst .obj (.reg dstReg)
          lowerCodeCFG retTy fuel curLbl phis (acc ++ [ins]) st3 k
    | .letOp dst ty op args k => do
      let (ins, st') ← lowerPrimOp st dst ty op args
      lowerCodeCFG retTy fuel curLbl phis (acc ++ ins) st' k
    | .alloc dst tag objs scalars k => do
      let (dstReg, st0) := st.freshVarReg dst
      let (ins, st1) ← emitCtorInitSeq st0 none dstReg tag objs scalars
      let st2 := st1.bindVar dst .obj (.reg dstReg)
      lowerCodeCFG retTy fuel curLbl phis (acc ++ ins) st2 k
    | .reuse dst slot tag objs scalars k => do
      let (slotTy, slotOp) ← st.lookupVar? slot
      if slotTy != .obj then none
      else
        let (dstReg, st0) := st.freshVarReg dst
        let (ins, st1) ← emitCtorInitSeq st0 (some slotOp) dstReg tag objs scalars
        let st2 := st1.bindVar dst .obj (.reg dstReg)
        lowerCodeCFG retTy fuel curLbl phis (acc ++ ins) st2 k
    | .rcInc src n k => do
      let (ty, op) ← st.lookupVar? src
      match ty with
      | .obj =>
        if n == 0 then lowerCodeCFG retTy fuel curLbl phis acc st k
        else
          let (incIns, st1) ← emitRtCall st none .void "lean_native_rt_inc" [(.ptr 0, op)]
          lowerCodeCFG retTy fuel curLbl phis (acc ++ List.replicate n incIns) st1 k
      | .scalar _ | .unit =>
        lowerCodeCFG retTy fuel curLbl phis acc st k
    | .rcDec src n k => do
      let (ty, op) ← st.lookupVar? src
      match ty with
      | .obj =>
        if n == 0 then lowerCodeCFG retTy fuel curLbl phis acc st k
        else
          let (decIns, st1) ← emitRtCall st none .void "lean_native_rt_dec" [(.ptr 0, op)]
          lowerCodeCFG retTy fuel curLbl phis (acc ++ List.replicate n decIns) st1 k
      | .scalar _ | .unit =>
        lowerCodeCFG retTy fuel curLbl phis acc st k
    | .call dst ty callee args k => do
      let argPairs ← args.mapM fun v => do
        let (vTy, op) ← st.lookupVar? v
        some (llvmTypeOfLNIR vTy, op)
      let argLLTys := argPairs.map (·.1)
      let dstLLTy := llvmTypeOfLNIR ty
      let (dstReg, st0) := st.freshVarReg dst
      let voidShim := ty == .unit && (lookupRuntimeShim? callee).any (·.retTy == .void)
      if voidShim then
        -- `void` runtime call: the `.unit` result is the constant `0 : i8`.
        let (callIns, st1) ← emitRtCall st none .void callee argPairs
        lowerCodeCFG retTy fuel curLbl phis (acc ++ [callIns]) (st1.bindVar dst .unit (.constInt .i8 0)) k
      else
      let (callIns, st1) ←
        if callee.startsWith "lean_native_rt_" then
          emitRtCall st0 (some dstReg) dstLLTy callee argPairs
        else
          let sigOk (pTys : List LNIRType) (rTy : LNIRType) : Bool :=
            pTys.map llvmTypeOfLNIR == argLLTys && llvmTypeOfLNIR rTy == dstLLTy
          match st0.localSigs.find? (·.1 == callee) with
          | some (_, pTys, rTy) =>
            if sigOk pTys rTy then some (LLVMInstr.call (some dstReg) dstLLTy callee argPairs, st0)
            else none
          | none =>
            match st0.externSigs.find? (·.1 == callee) with
            | some (_, pTys, rTy) =>
              if sigOk pTys rTy then
                some (LLVMInstr.call (some dstReg) dstLLTy callee argPairs, st0.needExtern callee)
              else none
            | none => none
      let st2 := st1.bindVar dst ty (.reg dstReg)
      lowerCodeCFG retTy fuel curLbl phis (acc ++ [callIns]) st2 k
    | .guard cond fast refFallback => do
      let (condOp, condIns, st1) ← lowerGuardCond st cond
      let (fastLbl, st2) := st1.freshBlk
      let (fallLbl, st3) := st2.freshBlk
      let st4 := st3.addBlock
        { label := curLbl, phis := phis, body := acc ++ condIns, term := .condBr condOp fastLbl fallLbl }
      let savedVars := st4.varTys
      let savedOps := st4.varOps
      let savedJps := st4.activeJps
      let st5 ← lowerCodeCFG retTy fuel fastLbl [] [] st4 fast
      let st6 : LowerState := { st5 with varTys := savedVars, varOps := savedOps, activeJps := savedJps }
      lowerCodeCFG retTy fuel fallLbl [] [] st6 refFallback
    | .jp id params body k => do
      let st1 ← st.registerJP id params body
      lowerCodeCFG retTy fuel curLbl phis acc st1 k
    | .jmp id args => do
      let (targetLbl, st1) ← st.recordJump id curLbl args
      some (st1.addBlock { label := curLbl, phis := phis, body := acc, term := .br targetLbl })
    | .cases scrut alts default? => do
      let (scrutTy, scrutOp) ← st.lookupVar? scrut
      let savedVars := st.varTys
      let savedOps := st.varOps
      let savedJps := st.activeJps
      match scrutTy with
      | .unit => none
      | .scalar s =>
        let w := intWidthOfScalar s
        let rec emitScalarAlts (remFuel : Nat) (lbl : BlockLabel) (curPhis : List PhiNode)
            (curIns : List LLVMInstr) (curSt : LowerState) (remAlts : List (LNIR0.Alt LNIR0.Code)) :
            Option LowerState :=
          match remFuel with
          | 0 => none
          | rf + 1 =>
            match remAlts with
            | [] =>
              match default? with
              | some defCode =>
                let sReset := { curSt with varTys := savedVars, varOps := savedOps, activeJps := savedJps }
                lowerCodeCFG retTy rf lbl curPhis curIns sReset defCode
              | none =>
                some (curSt.addBlock { label := lbl, phis := curPhis, body := curIns, term := .unreachable })
            | alt :: more => do
              let (bv, altBody) ←
                match alt with
                | .litAlt (.word s' bv) b => if s' == s then some (bv, b) else none
                | _ => none
              let (cmpBit, s1) := curSt.freshTmp
              let (hitLbl, s2) := s1.freshBlk
              let (missLbl, s3) := s2.freshBlk
              let cmpIns : LLVMInstr := .icmp cmpBit .eq (.int w) scrutOp (constWordOp s bv)
              let s4 := s3.addBlock
                { label := lbl, phis := curPhis, body := curIns ++ [cmpIns], term := .condBr (.reg cmpBit) hitLbl missLbl }
              let sHit := { s4 with varTys := savedVars, varOps := savedOps, activeJps := savedJps }
              let s5 ← lowerCodeCFG retTy rf hitLbl [] [] sHit altBody
              emitScalarAlts rf missLbl [] [] s5 more
        emitScalarAlts fuel curLbl phis acc st alts
      | .obj =>
        let (isScByte, stA) := st.freshTmp
        let (isScBit, stB) := stA.freshTmp
        let (isPtrBit, stC) := stB.freshTmp
        let (tReg, stD) := stC.freshTmp
        let (scCall, stE) ← emitRtCall stD (some isScByte) (.int .i8) "lean_native_rt_is_scalar" [(.ptr 0, scrutOp)]
        let (tgCall, st1) ← emitRtCall stE (some tReg) (.int .i32) "lean_native_rt_obj_tag" [(.ptr 0, scrutOp)]
        let preIns : List LLVMInstr :=
          [ scCall
          , .icmp isScBit .ne (.int .i8) (.reg isScByte) (.constInt .i8 0)
          , .icmp isPtrBit .eq (.int .i8) (.reg isScByte) (.constInt .i8 0)
          , tgCall ]
        let rec emitObjAlts (remFuel : Nat) (lbl : BlockLabel) (curPhis : List PhiNode)
            (curIns : List LLVMInstr) (curSt : LowerState) (remAlts : List (LNIR0.Alt LNIR0.Code)) :
            Option LowerState :=
          match remFuel with
          | 0 => none
          | rf + 1 =>
            match remAlts with
            | [] =>
              match default? with
              | some defCode =>
                let sReset := { curSt with varTys := savedVars, varOps := savedOps, activeJps := savedJps }
                lowerCodeCFG retTy rf lbl curPhis curIns sReset defCode
              | none =>
                some (curSt.addBlock { label := lbl, phis := curPhis, body := curIns, term := .unreachable })
            | alt :: more => do
              match alt with
              | .litAlt (.imm tg) altBody =>
                if tg ≥ 2 ^ 31 then none
                else
                  let (tagEq, s1) := curSt.freshTmp
                  let (hitBit, s2) := s1.freshTmp
                  let (hitLbl, s3) := s2.freshBlk
                  let (missLbl, s4) := s3.freshBlk
                  let eqIns : LLVMInstr := .icmp tagEq .eq (.int .i32) (.reg tReg) (.constInt .i32 (BitVec.ofNat 32 tg))
                  let andIns : LLVMInstr := .and_ hitBit .i1 (.reg isScBit) (.reg tagEq)
                  let s5 := s4.addBlock
                    { label := lbl, phis := curPhis, body := curIns ++ [eqIns, andIns],
                      term := .condBr (.reg hitBit) hitLbl missLbl }
                  let sHit := { s5 with varTys := savedVars, varOps := savedOps, activeJps := savedJps }
                  let s6 ← lowerCodeCFG retTy rf hitLbl [] [] sHit altBody
                  emitObjAlts rf missLbl [] [] s6 more
              | .litAlt _ _ => none
              | .ctorAlt tg objBinds scBinds altBody =>
                if tg ≥ 245 then none
                else if objBinds.isEmpty && scBinds.isEmpty then
                  let (cmpBit, s1) := curSt.freshTmp
                  let (hitLbl, s2) := s1.freshBlk
                  let (missLbl, s3) := s2.freshBlk
                  let cmpIns : LLVMInstr :=
                    .icmp cmpBit .eq (.int .i32) (.reg tReg) (.constInt .i32 (BitVec.ofNat 32 tg))
                  let s4 := s3.addBlock
                    { label := lbl, phis := curPhis, body := curIns ++ [cmpIns],
                      term := .condBr (.reg cmpBit) hitLbl missLbl }
                  let sHit := { s4 with varTys := savedVars, varOps := savedOps, activeJps := savedJps }
                  let s5 ← lowerCodeCFG retTy rf hitLbl [] [] sHit altBody
                  emitObjAlts rf missLbl [] [] s5 more
                else
                  let (tagEq, s1) := curSt.freshTmp
                  let (hitBit, s2) := s1.freshTmp
                  let (arityLbl, s3) := s2.freshBlk
                  let (hitLbl, s4) := s3.freshBlk
                  let (trapLbl, s5) := s4.freshBlk
                  let (missLbl, s6) := s5.freshBlk
                  let eqIns : LLVMInstr := .icmp tagEq .eq (.int .i32) (.reg tReg) (.constInt .i32 (BitVec.ofNat 32 tg))
                  -- `.imm` tagged scalars have `isPtrBit == false`, so they safely branch to `missLbl` without dereferencing:
                  let andIns : LLVMInstr := .and_ hitBit .i1 (.reg isPtrBit) (.reg tagEq)
                  let s7 := s6.addBlock
                    { label := lbl, phis := curPhis, body := curIns ++ [eqIns, andIns],
                      term := .condBr (.reg hitBit) arityLbl missLbl }
                  let (numObjsReg, s8) := s7.freshTmp
                  let (arityOk, s9) := s8.freshTmp
                  let (numCall, s10) ← emitRtCall s9 (some numObjsReg) (.int .i32) "lean_native_rt_ctor_num_objs"
                    [(.ptr 0, scrutOp)]
                  let arityCmp : LLVMInstr :=
                    .icmp arityOk .eq (.int .i32) (.reg numObjsReg) (.constInt .i32 (BitVec.ofNat 32 objBinds.length))
                  let s11 := s10.addBlock
                    { label := arityLbl, phis := [], body := [numCall, arityCmp],
                      term := .condBr (.reg arityOk) hitLbl trapLbl }
                  let s12 := s11.addBlock
                    { label := trapLbl, phis := [], body := [], term := .unreachable }
                  let mut sHit : LowerState := { s12 with varTys := savedVars, varOps := savedOps, activeJps := savedJps }
                  let mut bindIns : List LLVMInstr := []
                  for (bvId, idx) in objBinds.zipIdx do
                    let (r, sNext0) := sHit.freshVarReg bvId
                    let (getIns, sNext1) ← emitRtCall sNext0 (some r) (.ptr 0) "lean_native_rt_ctor_get"
                      [(.ptr 0, scrutOp), (.int .i32, .constInt .i32 (BitVec.ofNat 32 idx))]
                    bindIns := bindIns ++ [getIns]
                    sHit := sNext1.bindVar bvId .obj (.reg r)
                  let mut byteOff := objBinds.length * 8
                  for (bvId, bTy) in scBinds do
                    let (shimSym, w) ← ctorGetScalarShim? bTy
                    let (r, sNext0) := sHit.freshVarReg bvId
                    let (getScIns, sNext1) ← emitRtCall sNext0 (some r) (.int w) shimSym
                      [(.ptr 0, scrutOp), (.int .i32, .constInt .i32 (BitVec.ofNat 32 byteOff))]
                    bindIns := bindIns ++ [getScIns]
                    byteOff := byteOff + bTy.byteSize
                    sHit := sNext1.bindVar bvId (.scalar bTy) (.reg r)
                  let s13 ← lowerCodeCFG retTy rf hitLbl [] bindIns sHit altBody
                  emitObjAlts rf missLbl [] [] s13 more
        emitObjAlts fuel curLbl phis (acc ++ preIns) st1 alts

/-- Demand-driven join-point elaboration: only join points with `!incoming.isEmpty` are lowered into basic blocks,
    eliminating dead join points, orphaned child blocks, and dangling `PhiNode` predecessors by construction. -/
def drainDeferredJPs (retTy : LLVMType) : Nat → Nat → LowerState → Option LowerState
  | 0, _, _ => none
  | jpBudget + 1, codeFuel, st =>
    match st.allJps.find? (fun info => !info.incoming.isEmpty && !info.elaborated) with
    | none => some st
    | some info => do
      let marked := st.allJps.map fun j =>
        if j.uid == info.uid then { j with elaborated := true } else j
      let mut stBody : LowerState := { st with
        allJps := marked
        varTys := info.capVars
        varOps := info.capOps
        activeJps := info.capActiveJps }
      for p in info.params do
        stBody := stBody.bindVar p.id p.ty (.reg (jpPhiReg info.uid p.id))
      let stAfter ← lowerCodeCFG retTy codeFuel (jpLabel info.uid) [] [] stBody info.body
      drainDeferredJPs retTy jpBudget codeFuel stAfter

def attachJPPhis (st : LowerState) : Option (List LLVMBlock) :=
  st.blocks.mapM fun blk =>
    match st.allJps.find? (fun info => jpLabel info.uid == blk.label) with
    | none => some blk
    | some info =>
      if info.incoming.isEmpty then none
      else
        let phis := info.params.zipIdx.map fun (p, idx) =>
          let inc := info.incoming.map fun (predLbl, ops) =>
            (ops[idx]?.getD (.constInt .i8 0), predLbl)
          { dst := jpPhiReg info.uid p.id, ty := llvmTypeOfLNIR p.ty, incomings := inc : PhiNode }
        some { blk with phis := phis }

/-- Lower a single `LNIR0.Decl` to an `LLVMAst.LLVMFn` + required `RuntimeShimAbi` externs. -/
def lowerDeclToFn (localSigs : List (String × List LNIRType × LNIRType))
    (d : LNIR0.Decl) (fuel : Nat := 4096)
    (externSigs : List (String × List LNIRType × LNIRType) := []) : Option (LLVMFn × List String) := do
  if !hasNoDupNat (d.params.map (·.id)) then none
  else
    let retLLTy := llvmTypeOfLNIR d.retTy
    let mut st0 : LowerState := { localSigs := localSigs, externSigs := externSigs }
    let mut llParams : List LLVMParam := []
    for p in d.params do
      let (r, stNext) := st0.freshVarReg p.id
      let pTy := llvmTypeOfLNIR p.ty
      llParams := llParams ++ [{ ty := pTy, name := r }]
      st0 := stNext.bindVar p.id p.ty (.reg r)
    let st1 ← lowerCodeCFG retLLTy fuel "entry" [] [] st0 d.body
    let st2 ← drainDeferredJPs retLLTy fuel fuel st1
    let blocks ← attachJPPhis st2
    let fn : LLVMFn := {
      retTy := retLLTy
      name := d.name
      params := llParams
      blocks := blocks
    }
    some (fn, st2.externs)

/-- Fail-closed roundtrip self-verification through `LLVMAst.PP.ppModule` + `LLVMAst.parseModule`. -/
def verifyModuleRoundtrip (llMod : LLVMModule) : Option LLVMModule :=
  match LLVMAst.parseModule (LLVMAst.PP.ppModule llMod) with
  | some parsed => if parsed == llMod then some llMod else none
  | none => none

/-- Lower every declaration of `m` and collect the runtime-shim and `externSigs` declarations it uses. -/
def assembleModule (m : LNIR0.Module) (arch : TargetArch := .x86_64) : Option LLVMModule := do
  if !hasNoDupStr (m.decls.map (·.name)) then none
  else
    let localSigs := m.decls.map fun d => (d.name, d.params.map (·.ty), d.retTy)
    let mut fns : List LLVMFn := []
    let mut extNames : List String := []
    for d in m.decls do
      let (fn, exts) ← lowerDeclToFn localSigs d (externSigs := m.externSigs)
      fns := fns ++ [fn]
      for e in exts do
        if !extNames.contains e then extNames := extNames ++ [e]
    let externs ← extNames.mapM fun sym => do
      match lookupRuntimeShim? sym with
      | some abi => some (toLLVMExtern abi)
      | none =>
        let (_, pTys, rTy) ← m.externSigs.find? (·.1 == sym)
        some { name := sym, retTy := llvmTypeOfLNIR rTy, paramTys := pTys.map llvmTypeOfLNIR }
    let llMod : LLVMModule := {
      dataLayout := arch.dataLayout
      triple := arch.triple
      globals := []
      externs := externs
      fns := fns
    }
    some llMod

/-- Lower a complete `LNIR0.Module` to an `LLVMAst.LLVMModule` that survives `PP.ppModule` + `parseModule`. -/
def lowerModuleChecked (m : LNIR0.Module) (arch : TargetArch := .x86_64) : Option LLVMModule :=
  (assembleModule m arch).bind verifyModuleRoundtrip

/-- Fail-closed lowering (Spec Brief #149, Change 1): `none` outside the checked scalar fragment
`lfModule`, otherwise `lowerModuleChecked`. The default path `lowerModuleChecked` is unchanged. -/
def lowerModuleVerified (m : LNIR0.Module) (arch : TargetArch := .x86_64) : Option LLVMModule :=
  if LeanNative.Proofs.Lowering.LowerSim.lfModule m then lowerModuleChecked m arch else none

def lowerDeclChecked (d : LNIR0.Decl) (arch : TargetArch := .x86_64) : Option LLVMModule :=
  lowerModuleChecked { moduleName := d.name, decls := [d] } arch

/-- Single verified LLVM emitter for `LNIR0.Decl` (`0` unverified fallback emitters). -/
def emitDeclLLVM? (d : LNIR0.Decl) (arch : TargetArch := .x86_64) : Option String :=
  (lowerDeclChecked d arch).map LLVMAst.PP.ppModule

/-- Single verified LLVM emitter for `LNIR0.Module` (`0` unverified fallback emitters). -/
def emitModuleLLVM? (m : LNIR0.Module) (arch : TargetArch := .x86_64) : Option String :=
  (lowerModuleChecked m arch).map LLVMAst.PP.ppModule

end LeanNative.Backend.LLVMLower
