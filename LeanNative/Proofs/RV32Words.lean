import LeanNative.Semantics.RV32Branch
import LeanNative.Proofs.RV32Normalize

set_option autoImplicit false

namespace LeanNative.RV32Words

open RV32Leaf RV32Scalar

def WordFn : Nat → Type
  | 0 => UInt32
  | count + 1 => UInt32 → WordFn count

def invoke (regs : Reg → UInt32) : (count : Nat) → Nat → WordFn count → UInt32
  | 0, _, value => value
  | count + 1, index, fn => invoke regs count (index + 1) (fn (regs (Fin.ofNat 32 index)))

structure Validated (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (count : Nat) (source : WordFn count) : Prop where
  supported : 1 ≤ count ∧ count ≤ 8
  entry : aligned compressed pc
  widths : widthCheck compressed bytes = true
  fits : pc.toNat + bytes.length ≤ 2^32
  witness : Loaded (image pc bytes) pc bytes
  inferred : ∃ expr, inferImage pc bytes = some expr ∧ ∀ regs, expr.eval regs = invoke regs count 10 source
  execution : Refines (image pc bytes) pc (fun regs => invoke regs count 10 source)

theorem Validated.firstExit {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source) :
    FirstExitResult compressed pc bytes (fun regs => invoke regs count 10 source) :=
  proof.execution.bounded.firstExit

theorem validate (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (count : Nat) (source : WordFn count) (expr : RV32Scalar.Expr)
    (supported : 1 ≤ count ∧ count ≤ 8) (entry : aligned compressed pc)
    (widths : widthCheck compressed bytes = true) (fits : pc.toNat + bytes.length ≤ 2^32)
    (checked : inferImage pc bytes = some expr)
    (same : ∀ regs, expr.eval regs = invoke regs count 10 source) :
    Validated compressed pc bytes count source := by
  refine ⟨supported, entry, widths, fits, image_loaded fits, ⟨expr, checked, same⟩, ?_⟩
  simp only [← same]
  apply infer_correct (fuel := bytes.length)
  unfold inferImage at checked
  split at checked <;> first | exact checked | contradiction

theorem distribute (left right mask : UInt32) :
    (left ^^^ right) &&& mask = (left &&& mask) ^^^ (right &&& mask) := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro index _
  simp [Bool.and_xor_distrib_right]

private theorem all_bits : ∀ index : Fin 32, (0xffffffff : UInt32).toBitVec.getLsbD index.val = true := by
  decide +kernel

theorem disjoint (control yes no : UInt32) :
    (control &&& yes) ^^^ ((control ^^^ 0xffffffff) &&& no) =
    (control &&& yes) ||| ((control ^^^ 0xffffffff) &&& no) := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro index bound
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_or,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  rw [all_bits ⟨index, bound⟩]
  cases control.toBitVec.getLsbD index <;> simp

private theorem shift_order (left right low high : UInt32) :
    (left <<< low) ||| (right >>> high) = (right >>> high) ||| (left <<< low) := UInt32.or_comm _ _

open Lean Meta Elab Tactic

elab "rv32_words" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``Validated 5 do throwError "expected RV32Words.Validated"
  let #[compressed, pc, bytes, count, source] := target.getAppArgs | failure
  let some name := source.constName? | throwError "expected a named word function"
  let answer ← ofExceptKernelException <| Kernel.whnf (← getEnv) (← getLCtx)
    (mkApp2 (mkConst ``inferImage) pc bytes)
  unless answer.isAppOfArity ``Option.some 2 do throwError "unsupported RV32 leaf or ABI violation"
  let expr ← withTransparency .all <| reduce answer.appArg!
  replaceMainGoal (← goal.apply (mkApp6 (mkConst ``validate) compressed pc bytes count source expr))
  let fn := mkIdent name
  evalTactic (← `(tactic| (decide +kernel; unfold aligned; decide +kernel; decide +kernel; decide +kernel; decide +kernel)))
  evalTactic (← `(tactic| (intro regs; simp only [invoke, $fn:ident, RV32Scalar.Expr.eval,
      RV32Leaf.Op.eval, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, shift_order]
    <;> first
      | rfl
      | rv32_normalize
      | (simp only [distribute]; ac_rfl)
      | (rw [disjoint]; ac_rfl))))

end LeanNative.RV32Words
