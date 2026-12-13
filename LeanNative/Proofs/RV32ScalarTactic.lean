import Lean
import LeanNative.Proofs.RV32Normalize
import LeanNative.Semantics.RV32Counted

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

private def agreesAtZero (expr : RV32Scalar.Expr) (source : UInt32 → UInt32 → UInt32) : Bool :=
  expr.eval (fun _ => 0) == source 0 0

elab "rv32_scalar" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``Implements 3 do throwError "expected RV32Scalar.Implements"
  let #[pc, bytes, source] := target.getAppArgs | throwError "missing scalar arguments"
  let request := mkApp2 (mkConst ``inferImage) pc bytes
  let answer ← withTransparency .all <| whnf request
  unless answer.isAppOfArity ``Option.some 2 do throwError "unsupported RV32 leaf or ABI violation"
  let expr ← withTransparency .all <| reduce answer.appArg!
  let probe ← withTransparency .all <| whnf (mkApp2 (mkConst ``agreesAtZero) expr source)
  if probe.isConstOf ``Bool.false then throwError "RV32 result differs at zero inputs"
  let goals ← goal.apply (mkApp4 (mkConst ``source_correct) pc bytes source expr)
  replaceMainGoal goals
  let some name := source.getAppFn.constName? | throwError "expected a named source definition"
  let fn := mkIdent name
  evalTactic (← `(tactic| first | rfl | decide +kernel))
  evalTactic (← `(tactic| (intro regs; rw [$fn:ident] <;> simp only [LeanNative.RV32Scalar.Expr.eval,
    LeanNative.RV32Leaf.Op.eval, unsigned_order, Bool.false_eq_true, ↓reduceIte]
    <;> first | rv32_normalize | solve | repeat' first
      | rfl
      | exact UInt32.add_comm _ _
      | exact UInt32.xor_comm _ _
      | exact UInt32.mul_comm _ _
      | exact UInt32.and_comm _ _
      | exact UInt32.or_comm _ _
      | rv32_congr)))

private theorem minimum_strict (left right : UInt32) :
    min left right = if left < right then left else right := by
  simp only [UInt32.min_def, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le]
  split <;> split <;> first | rfl | (apply UInt32.toNat_inj.mp; omega)

elab "rv32_branch" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``BoundedImplements 3 do throwError "expected BoundedImplements"
  let #[pc, bytes, source] := target.getAppArgs | throwError "missing branch arguments"
  let pre ← withTransparency .all <| whnf (mkApp2 (mkConst ``inferPrefix) pc bytes)
  unless pre.isAppOfArity ``Option.some 2 do throwError "unsupported branch prefix"
  let block ← withTransparency .all <| reduce pre.appArg!
  let entry := mkApp2 (mkConst ``RV32Block.finish) pc block
  let answer ← withTransparency .all <| whnf (mkApp3 (mkConst ``inferDecision) pc bytes entry)
  unless answer.isAppOfArity ``Option.some 2 do throwError "unsupported branch or successor"
  let decision ← withTransparency .all <| reduce answer.appArg!
  let valid ← withTransparency .all <| whnf (mkApp4 (mkConst ``checkPrefix) pc bytes block decision)
  unless valid.isConstOf ``Bool.true do throwError "invalid branch extent or prefix ABI violation"
  replaceMainGoal (← goal.apply (mkApp5 (mkConst ``prefix_source_correct) pc bytes source block decision))
  let some name := source.getAppFn.constName? | throwError "expected a named source definition"
  let fn := mkIdent name
  evalTactic (← `(tactic| first | rfl | decide +kernel))
  evalTactic (← `(tactic| (intro regs; rw [$fn:ident] <;> simp [Decision.eval, testBranch, blockRegs, symbolic,
    LeanNative.RV32Leaf.State.read, LeanNative.RV32Scalar.Expr.eval, LeanNative.RV32Leaf.Op.eval,
    minimum_strict, UInt32.max_def, UInt32.add_comm, UInt32.xor_comm]
    <;> first | rfl | (try simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le])
    <;> (repeat' split) <;> first | rfl | (apply UInt32.toNat_inj.mp; omega) | rv32_normalize | omega)))

private def proveRecurrence (name : Name) : TacticM Unit := do
  let fn := mkIdent name
  evalTactic (← `(tactic| (intro acc; rw [$fn:ident]; rfl)))
  evalTactic (← `(tactic| (intro regs nonzero; rw [$fn:ident]; simp [nonzero, blockRegs, symbolic,
    LeanNative.RV32Scalar.Expr.eval, LeanNative.RV32Leaf.Op.eval, UInt32.xor_comm, UInt32.add_comm]
    <;> first | rfl | (congr 1 <;> rv32_normalize))))

private def loopHeadName (name : Name) : MetaM (Option Name) := do
  let some value := (← getConstInfo name).value? | return none
  lambdaTelescope value fun _ body => do
    let some head := body.getAppFn.constName? | return none
    if ← isRecursiveDefinition head then return some head
    return none

private def provePrefixedLoop (pc bytes source pre : Lean.Expr) (name core : Name) : TacticM Unit := do
  let answer ← withTransparency .all <| whnf (mkApp3 (mkConst ``inferLoopBody) pc bytes pre)
  unless answer.isAppOfArity ``Option.some 2 do throwError "unsupported loop body after preheader"
  let block ← withTransparency .all <| reduce answer.appArg!
  let valid ← withTransparency .all <| whnf (mkApp4 (mkConst ``checkLoopPrefix) pc bytes pre block)
  unless valid.isConstOf ``Bool.true do throwError "invalid loop preheader, layout or ABI violation"
  let goal ← getMainGoal
  replaceMainGoal (← goal.apply (mkApp6 (mkConst ``prefixed_counted_correct) pc bytes source
    (mkConst core) pre block))
  let fn := mkIdent name
  evalTactic (← `(tactic| first | rfl | decide +kernel))
  evalTactic (← `(tactic| (intro regs; rw [$fn:ident]; simp only [blockRegs, symbolic,
    LeanNative.RV32Scalar.Expr.eval, LeanNative.RV32Leaf.Op.eval, List.foldl_cons, List.foldl_nil,
    ↓reduceIte] <;> first | rfl | (congr 1 <;> rv32_normalize))))
  proveRecurrence core

elab "rv32_counted" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``BoundedImplements 3 do throwError "expected BoundedImplements"
  let #[pc, bytes, source] := target.getAppArgs | throwError "missing loop arguments"
  let answer ← withTransparency .all <| whnf (mkApp2 (mkConst ``inferCounted) pc bytes)
  unless answer.isAppOfArity ``Option.some 2 do throwError "unsupported loop body"
  let block ← withTransparency .all <| reduce answer.appArg!
  let dec ← withTransparency .all <| whnf (mkApp (mkConst ``decrements) block)
  unless dec.isConstOf ``Bool.true do throwError "loop counter does not decrement"
  let valid ← withTransparency .all <| whnf (mkApp3 (mkConst ``checkCounted) pc bytes block)
  unless valid.isConstOf ``Bool.true do throwError "invalid loop layout or ABI violation"
  replaceMainGoal (← goal.apply (mkApp4 (mkConst ``counted_source_correct) pc bytes source block))
  let some name := source.getAppFn.constName? | throwError "expected a named source definition"
  evalTactic (← `(tactic| first | rfl | decide +kernel))
  proveRecurrence name

elab "rv32_validate" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOfArity ``BoundedImplements 3 do throwError "expected BoundedImplements"
  let #[pc, bytes, source] := target.getAppArgs | throwError "missing validation arguments"
  let loop ← withTransparency .all <| whnf (mkApp2 (mkConst ``inferCounted) pc bytes)
  if loop.isAppOfArity ``Option.some 2 then return ← evalTactic (← `(tactic| rv32_counted))
  if let some name := source.getAppFn.constName? then
    if ← isRecursiveDefinition name then throwError "recursive source requires a validated loop"
    if let some core ← loopHeadName name then
      let setup ← withTransparency .all <| whnf (mkApp2 (mkConst ``inferPreheader) pc bytes)
      unless setup.isAppOfArity ``Option.some 2 do throwError "recursive wrapper requires a validated loop"
      let block ← withTransparency .all <| reduce setup.appArg!
      return ← provePrefixedLoop pc bytes source block name core
  let pre ← withTransparency .all <| whnf (mkApp2 (mkConst ``inferPrefix) pc bytes)
  if pre.isAppOfArity ``Option.some 2 then evalTactic (← `(tactic| rv32_branch))
  else evalTactic (← `(tactic| (apply Implements.toBounded; rv32_scalar)))

end LeanNative.RV32Scalar
