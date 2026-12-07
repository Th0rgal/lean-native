import LeanNative.Backend.TargetIR
import LeanNative.Backend.LLVMAst

/-!
# `VeIR`-Style `bv_decide`-Reducible Leaf LLVM Validator (`LeanNative.Backend.VeIRValidator`)

Executable poison-aware (`VeIRWord`: explicit `.poison` vs. `.bits w bv`, matching `opencompl/veir`
`Veir.Data.LLVM.Int` and `opencompl/lean-mlir` `InstCombine` SSA poison semantics) leaf LLVM
function evaluator written purely over `BitVec` operations so `simp` + `bv_decide` reduces
symbolic leaf `LLVMFn` equivalence goals to bitvector SAT + LRAT kernel certificates!

Proved bisimilar to `LLVMAst.stepInstr` in `LeanNative.Proofs.VeIRValidatorProofs` (connecting
transitively to `opencompl/lean-mlir` via `verification/lean-mlir-bridge/`).
-/

namespace LeanNative.Backend.VeIRValidator

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst

/-- Explicit poison-aware fixed-width SSA word (`.poison` = LLVM `poison`, `.bits w bv` = defined clamped word). -/
inductive VeIRWord where
  | poison
  | bits (w : IntWidth) (bv : BitVec 64)
  deriving Repr, DecidableEq, Inhabited

/-- Leaf SSA execution outcome: `.ub` if immediate UB or unsupported non-leaf op occurs, `.ok word` if UB-free. -/
inductive VeIROutcome where
  | ub
  | ok (val : VeIRWord)
  deriving Repr, DecidableEq, Inhabited

abbrev VeIREnv := List (RegName × VeIRWord)

def lookupVeIR? (env : VeIREnv) (r : RegName) : Option VeIRWord :=
  (env.find? (·.1 == r)).map Prod.snd

def bindVeIR (env : VeIREnv) (r : RegName) (v : VeIRWord) : VeIREnv :=
  (r, v) :: env.filter (·.1 != r)

def maskWidth (w : IntWidth) : BitVec 64 :=
  match w with
  | .i1  => 0x1#64
  | .i8  => 0xFF#64
  | .i16 => 0xFFFF#64
  | .i32 => 0xFFFFFFFF#64
  | .i64 | .i128 | .i256 | .i512 => 0xFFFFFFFFFFFFFFFF#64

def widthBound64 (w : IntWidth) : BitVec 64 :=
  match w with
  | .i1  => 1#64
  | .i8  => 8#64
  | .i16 => 16#64
  | .i32 => 32#64
  | .i64 => 64#64
  | .i128 => 128#64
  | .i256 => 256#64
  | .i512 => 512#64

def clampWidth (w : IntWidth) (bv : BitVec 64) : BitVec 64 :=
  bv &&& maskWidth w

def signExtendWidth (w : IntWidth) (bv : BitVec 64) : BitVec 64 :=
  let c := clampWidth w bv
  match w with
  | .i1  => if (c &&& 0x1#64) != 0#64 then c ||| 0xFFFFFFFFFFFFFFFE#64 else c
  | .i8  => if (c &&& 0x80#64) != 0#64 then c ||| 0xFFFFFFFFFFFFFF00#64 else c
  | .i16 => if (c &&& 0x8000#64) != 0#64 then c ||| 0xFFFFFFFFFFFF0000#64 else c
  | .i32 => if (c &&& 0x80000000#64) != 0#64 then c ||| 0xFFFFFFFF00000000#64 else c
  | .i64 | .i128 | .i256 | .i512 => c

/-- Evaluate an `Operand` at expected width `w`: returns `none` on UB/ill-typed operand,
    `some .poison` on LLVM `poison`, and `some (.bits w bv)` on a defined `w`-bit word. -/
def evalVeIROperand (env : VeIREnv) (w : IntWidth) : Operand → Option VeIRWord
  | .reg r => do
    let vw ← lookupVeIR? env r
    match vw with
    | .poison => some .poison
    | .bits w' bits => if w == w' then some (.bits w (clampWidth w bits)) else none
  | .constInt cw bits =>
    match cw, bits with
    | .i1, bits =>
      if w == .i1 then some (.bits .i1 (if bits == 1#1 then 1#64 else 0#64)) else none
    | .i8, bits =>
      if w == .i8 then some (.bits .i8 (bits.zeroExtend 64)) else none
    | .i16, bits =>
      if w == .i16 then some (.bits .i16 (bits.zeroExtend 64)) else none
    | .i32, bits =>
      if w == .i32 then some (.bits .i32 (bits.zeroExtend 64)) else none
    | .i64, bits =>
      if w == .i64 then some (.bits .i64 bits) else none
    | _, _ => none
  | .constZero =>
    if w.bits ≤ 64 then some (.bits w 0#64) else none
  | .poison | .constUndef =>
    if w.bits ≤ 64 then some .poison else none
  | _ => none

/-- Step one leaf SSA `LLVMInstr` in the `VeIR` poison-aware bitvector domain (`w.bits ≤ 64`). -/
def stepVeIRInstr (env : VeIREnv) (ins : LLVMInstr) : Option VeIREnv :=
  let evalBin (dst : RegName) (fl : OverflowFlags) (w : IntWidth) (lhs rhs : Operand)
      (f : BitVec 64 → BitVec 64 → BitVec 64) : Option VeIREnv := do
    if fl != .none || w.bits > 64 then none
    else
      let va ← evalVeIROperand env w lhs
      let vb ← evalVeIROperand env w rhs
      match va, vb with
      | .bits _ a, .bits _ b => some (bindVeIR env dst (.bits w (clampWidth w (f a b))))
      | _, _ => some (bindVeIR env dst .poison)
  match ins with
  | .add dst fl w lhs rhs => evalBin dst fl w lhs rhs (· + ·)
  | .sub dst fl w lhs rhs => evalBin dst fl w lhs rhs (· - ·)
  | .mul dst fl w lhs rhs => evalBin dst fl w lhs rhs (· * ·)
  | .and_ dst w lhs rhs   => evalBin dst .none w lhs rhs (· &&& ·)
  | .or_ dst w lhs rhs    => evalBin dst .none w lhs rhs (· ||| ·)
  | .xor dst w lhs rhs    => evalBin dst .none w lhs rhs (· ^^^ ·)
  | .shl dst fl w lhs rhs => do
    if fl != .none || w.bits > 64 then none
    else
      let va ← evalVeIROperand env w lhs
      let vb ← evalVeIROperand env w rhs
      match va, vb with
      | .bits _ a, .bits _ b =>
        if (clampWidth w b).ult (widthBound64 w) then
          some (bindVeIR env dst (.bits w (clampWidth w (a <<< (clampWidth w b)))))
        else
          some (bindVeIR env dst .poison)
      | _, _ => some (bindVeIR env dst .poison)
  | .lshr dst ex w lhs rhs => do
    if ex || w.bits > 64 then none
    else
      let va ← evalVeIROperand env w lhs
      let vb ← evalVeIROperand env w rhs
      match va, vb with
      | .bits _ a, .bits _ b =>
        if (clampWidth w b).ult (widthBound64 w) then
          some (bindVeIR env dst (.bits w (clampWidth w ((clampWidth w a) >>> (clampWidth w b)))))
        else
          some (bindVeIR env dst .poison)
      | _, _ => some (bindVeIR env dst .poison)
  | .ashr dst ex w lhs rhs => do
    if ex || w.bits > 64 then none
    else
      let va ← evalVeIROperand env w lhs
      let vb ← evalVeIROperand env w rhs
      match va, vb with
      | .bits _ a, .bits _ b =>
        if (clampWidth w b).ult (widthBound64 w) then
          some (bindVeIR env dst (.bits w (clampWidth w ((signExtendWidth w a).sshiftRight' (clampWidth w b)))))
        else
          some (bindVeIR env dst .poison)
      | _, _ => some (bindVeIR env dst .poison)
  | .udiv dst ex w lhs rhs => do
    if ex || w.bits > 64 then none
    else
      let va ← evalVeIROperand env w lhs
      let vb ← evalVeIROperand env w rhs
      match va, vb with
      | _, .poison => none -- division by poison is immediate UB in LLVM
      | _, .bits _ b =>
        if clampWidth w b == 0#64 then none -- division by 0 is immediate UB in LLVM
        else
          match va with
          | .poison => some (bindVeIR env dst .poison)
          | .bits _ a => some (bindVeIR env dst (.bits w (clampWidth w ((clampWidth w a) / (clampWidth w b)))))
  | .urem dst w lhs rhs => do
    if w.bits > 64 then none
    else
      let va ← evalVeIROperand env w lhs
      let vb ← evalVeIROperand env w rhs
      match va, vb with
      | _, .poison => none
      | _, .bits _ b =>
        if clampWidth w b == 0#64 then none
        else
          match va with
          | .poison => some (bindVeIR env dst .poison)
          | .bits _ a => some (bindVeIR env dst (.bits w (clampWidth w ((clampWidth w a) % (clampWidth w b)))))
  | .icmp dst pred (.int w) lhs rhs => do
    if w.bits > 64 then none
    else
      let va ← evalVeIROperand env w lhs
      let vb ← evalVeIROperand env w rhs
      match va, vb with
      | .bits _ a, .bits _ b =>
        let ca := clampWidth w a
        let cb := clampWidth w b
        let sa := signExtendWidth w a
        let sb := signExtendWidth w b
        let bit : Bool :=
          match pred with
          | .eq  => ca == cb
          | .ne  => ca != cb
          | .ult => ca.ult cb
          | .ule => ca.ule cb
          | .ugt => cb.ult ca
          | .uge => cb.ule ca
          | .slt => sa.slt sb
          | .sle => sa.sle sb
          | .sgt => sb.slt sa
          | .sge => sb.sle sa
        some (bindVeIR env dst (.bits .i1 (if bit then 1#64 else 0#64)))
      | _, _ => some (bindVeIR env dst .poison)
  | .select dst cond (.int w) tOp fOp => do
    if w.bits > 64 then none
    else
      let vc ← evalVeIROperand env .i1 cond
      let vt ← evalVeIROperand env w tOp
      let vf ← evalVeIROperand env w fOp
      match vc with
      | .poison => some (bindVeIR env dst .poison)
      | .bits _ cb =>
        if (cb &&& 1#64) != 0#64 then some (bindVeIR env dst vt)
        else some (bindVeIR env dst vf)
  | .zext dst w1 src w2 => do
    if !(w1.bits < w2.bits) || w2.bits > 64 then none
    else
      let vs ← evalVeIROperand env w1 src
      match vs with
      | .poison => some (bindVeIR env dst .poison)
      | .bits _ a => some (bindVeIR env dst (.bits w2 (clampWidth w2 (clampWidth w1 a))))
  | .sext dst w1 src w2 => do
    if !(w1.bits < w2.bits) || w2.bits > 64 then none
    else
      let vs ← evalVeIROperand env w1 src
      match vs with
      | .poison => some (bindVeIR env dst .poison)
      | .bits _ a => some (bindVeIR env dst (.bits w2 (clampWidth w2 (signExtendWidth w1 a))))
  | .trunc dst w1 src w2 => do
    if !(w2.bits < w1.bits) || w1.bits > 64 then none
    else
      let vs ← evalVeIROperand env w1 src
      match vs with
      | .poison => some (bindVeIR env dst .poison)
      | .bits _ a => some (bindVeIR env dst (.bits w2 (clampWidth w2 a)))
  | _ => none

def evalVeIRInstrs : VeIREnv → List LLVMInstr → Option VeIREnv
  | env, [] => some env
  | env, i :: rest => do
    let env' ← stepVeIRInstr env i
    evalVeIRInstrs env' rest

def bindVeIRParams : List LLVMParam → List (BitVec 64) → VeIREnv → Option VeIREnv
  | [], [], acc => some acc
  | p :: ps, bv :: bvs, acc =>
    match p.ty with
    | .int pw =>
      if pw.bits ≤ 64 then
        bindVeIRParams ps bvs (bindVeIR acc p.name (.bits pw (clampWidth pw bv)))
      else none
    | _ => none
  | _, _, _ => none

/-- Evaluate a single-block leaf `LLVMFn` on concrete 64-bit word arguments in the `VeIR` poison domain. -/
def evalVeIRLeafFn (fn : LLVMFn) (argWords : List (BitVec 64)) : VeIROutcome :=
  match fn.blocks, fn.retTy with
  | [blk], .int retW =>
    if !blk.phis.isEmpty || retW.bits > 64 then .ub
    else
      match bindVeIRParams fn.params argWords [] with
      | none => .ub
      | some env0 =>
        match evalVeIRInstrs env0 blk.body, blk.term with
        | some envF, .ret (some (.int rw, retOp)) =>
          if rw != retW then .ub
          else
            match evalVeIROperand envF retW retOp with
            | some wVal => .ok wVal
            | none => .ub
        | _, _ => .ub
  | _, _ => .ub

/-- Poison-aware leaf LLVM refinement predicate for 1-arg 64-bit leaf functions. -/
def VeIRLeafRefines1 (fnRef fnOpt : LLVMFn) : Prop :=
  ∀ a : BitVec 64,
    match evalVeIRLeafFn fnRef [a] with
    | .ub => True
    | .ok .poison => evalVeIRLeafFn fnOpt [a] ≠ .ub
    | .ok (.bits w v) => evalVeIRLeafFn fnOpt [a] = .ok (.bits w v)

/-- Poison-aware leaf LLVM refinement predicate for 2-arg 64-bit leaf functions. -/
def VeIRLeafRefines2 (fnRef fnOpt : LLVMFn) : Prop :=
  ∀ a b : BitVec 64,
    match evalVeIRLeafFn fnRef [a, b] with
    | .ub => True
    | .ok .poison => evalVeIRLeafFn fnOpt [a, b] ≠ .ub
    | .ok (.bits w v) => evalVeIRLeafFn fnOpt [a, b] = .ok (.bits w v)

end LeanNative.Backend.VeIRValidator
