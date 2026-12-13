import Lean
import LeanNative.Semantics.RV32ScalarLoaded

set_option autoImplicit false

namespace LeanNative.RV32Scalar

open Lean Meta Elab Tactic

private theorem unsigned_order (left right yes no : UInt32) :
    (if left ≤ right then yes else no) = (if right < left then no else yes) := by
  simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le]
  split <;> split <;> first | rfl | omega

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
      | congr 1)))

end LeanNative.RV32Scalar
