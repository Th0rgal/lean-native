import Lean
import LeanNative.Semantics.RV32Branch

set_option autoImplicit false

namespace LeanNative.RV32Scalar

open Lean Meta Elab Tactic

private theorem unsigned_order (left right yes no : UInt32) :
    (if left ≤ right then yes else no) = (if right < left then no else yes) := by
  simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le]
  split <;> split <;> first | rfl | omega

elab "rv32_congr" : tactic => withMainContext do
  let some (_, lhs, rhs) := (← getMainTarget).eq? | failure
  unless lhs.getAppFn.isConst && lhs.getAppFn == rhs.getAppFn && lhs.isApp do failure
  evalTactic (← `(tactic| congr 1))

elab "rv32_scalar" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``Implements 3 do throwError "expected RV32Scalar.Implements"
  let #[pc, bytes, source] := target.getAppArgs | throwError "missing scalar arguments"
  let request := mkApp2 (mkConst ``inferImage) pc bytes
  let answer ← withTransparency .all <| whnf request
  unless answer.isAppOfArity ``Option.some 2 do throwError "unsupported RV32 leaf or ABI violation"
  let expr ← withTransparency .all <| reduce answer.appArg!
  let goals ← goal.apply (mkApp4 (mkConst ``source_correct) pc bytes source expr)
  replaceMainGoal goals
  let some name := source.getAppFn.constName? | throwError "expected a named source definition"
  let fn := mkIdent name
  evalTactic (← `(tactic| first | rfl | decide +kernel))
  evalTactic (← `(tactic| (intro regs; simp only [$fn:ident, LeanNative.RV32Scalar.Expr.eval,
    LeanNative.RV32Leaf.Op.eval, unsigned_order, Bool.false_eq_true, ↓reduceIte]
    <;> solve | repeat' first
      | rfl
      | exact UInt32.add_comm _ _
      | exact UInt32.xor_comm _ _
      | exact UInt32.mul_comm _ _
      | exact UInt32.and_comm _ _
      | exact UInt32.or_comm _ _
      | rv32_congr)))

elab "rv32_branch" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``BoundedImplements 3 do throwError "expected BoundedImplements"
  let #[pc, bytes, source] := target.getAppArgs | throwError "missing branch arguments"
  let answer ← withTransparency .all <| whnf (mkApp2 (mkConst ``inferDecision) pc bytes)
  unless answer.isAppOfArity ``Option.some 2 do throwError "unsupported branch or successor"
  let decision ← withTransparency .all <| reduce answer.appArg!
  replaceMainGoal (← goal.apply (mkApp4 (mkConst ``branch_source_correct) pc bytes source decision))
  let some name := source.getAppFn.constName? | throwError "expected a named source definition"
  let fn := mkIdent name
  evalTactic (← `(tactic| first | rfl | decide +kernel))
  evalTactic (← `(tactic| (intro regs; simp [$fn:ident, Decision.eval, testBranch,
    LeanNative.RV32Leaf.State.read, LeanNative.RV32Scalar.Expr.eval, LeanNative.RV32Leaf.Op.eval,
    UInt32.min_def, UInt32.max_def, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le]
    <;> (repeat' split) <;> first | rfl | (apply UInt32.toNat_inj.mp; omega) | omega)))

elab "rv32_validate" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOfArity ``BoundedImplements 3 do throwError "expected BoundedImplements"
  let #[pc, bytes, _] := target.getAppArgs | throwError "missing validation arguments"
  let fetch := mkApp2 (mkConst ``image) pc bytes
  let firstInst ← withTransparency .all <| whnf (mkApp2 (mkConst ``RV32Leaf.fetchInst) fetch pc)
  unless firstInst.isAppOfArity ``Option.some 2 do throwError "invalid entry instruction"
  let inst ← withTransparency .all <| whnf firstInst.appArg!
  if inst.isAppOf ``RV32Leaf.Inst.branch then evalTactic (← `(tactic| rv32_branch))
  else evalTactic (← `(tactic| (apply Implements.toBounded; rv32_scalar)))

end LeanNative.RV32Scalar
