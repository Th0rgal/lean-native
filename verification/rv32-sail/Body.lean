import Words
import LeanNative.Proofs.RV32Words

set_option autoImplicit false

namespace LeanNative.RV32Sail

open LeanRV32D LeanRV32D.Functions RV32Leaf RV32Block RV32Scalar RV32Words

def supported : Action → Bool
  | .binary false .add .. | .binary false .sub .. | .binary false .and ..
  | .binary false .or .. | .binary false .xor .. => true
  | .shiftWord .. => true
  | .immediate .xor _ imm => decide (imm = 0xffffffff)
  | _ => false

noncomputable def dispatch (assign : Assignment) : SailM ExecutionResult :=
  let dst := index assign.dst
  match assign.action with
  | .binary false op left right =>
    let run := execute_RTYPE (index right) (index left) dst
    match op with
    | .add => run .ADD
    | .sub => run .SUB
    | .and => run .AND
    | .or => run .OR
    | .xor => run .XOR
    | _ => pure (.Illegal_Instruction ())
  | .shiftWord left src amount =>
    execute_SHIFTIOP (BitVec.ofNat 6 amount.val) (index src) dst (if left then .SLLI else .SRLI)
  | .immediate .xor src imm =>
    if imm = 0xffffffff then execute_ITYPE 0xfff (index src) dst .XORI
    else pure (.Illegal_Instruction ())
  | _ => pure (.Illegal_Instruction ())

theorem dispatch_correct (pc : UInt32) (regs : Reg → UInt32) (assign : Assignment)
    (ok : supported assign.action = true) :
    Runs (dispatch assign) ⟨pc, regs⟩ RETIRE_SUCCESS ⟨pc, update (fun _ => 0) regs assign⟩ := by
  obtain ⟨dst, action⟩ := assign
  change supported action = true at ok
  cases action with
  | binary short op left right =>
    cases short <;> cases op <;> try contradiction
    · exact binary .add ⟨pc, regs⟩ dst left right
    · exact binary .sub ⟨pc, regs⟩ dst left right
    · exact binary .xor ⟨pc, regs⟩ dst left right
    · exact binary .or ⟨pc, regs⟩ dst left right
    · exact binary .and ⟨pc, regs⟩ dst left right
  | shiftWord left src amount =>
    cases left
    · exact (shifts ⟨pc, regs⟩ dst src amount).2
    · exact (shifts ⟨pc, regs⟩ dst src amount).1
  | immediate op src imm =>
    cases op <;> simp [supported] at ok
    subst imm
    exact complement ⟨pc, regs⟩ dst src
  | _ => contradiction

noncomputable def actions : List Assignment → SailM (List ExecutionResult)
  | [] => pure []
  | assign :: rest => do
    let result ← dispatch assign
    let results ← actions rest
    pure (result :: results)

theorem actions_correct (pc : UInt32) (regs : Reg → UInt32) (block : List Assignment)
    (ok : block.all (fun assign => supported assign.action) = true) :
    Runs (actions block) ⟨pc, regs⟩ (List.replicate block.length RETIRE_SUCCESS)
      ⟨pc, block.foldl (update (fun _ => 0)) regs⟩ := by
  induction block generalizing regs with
  | nil => exact .done
  | cons head tail ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [actions, List.length_cons, List.replicate_succ, List.foldl_cons]
    apply Runs.bind (dispatch_correct pc regs head first)
    apply Runs.bind (ih _ rest)
    exact .done

def covers (pc : UInt32) (bytes : List UInt8) : Bool :=
  match scan (image pc bytes) pc bytes.length with
  | none => false
  | some block => block.all fun assign => supported assign.action

def BodyResult (pc : UInt32) (bytes : List UInt8) (result : (Reg → UInt32) → UInt32) : Prop :=
  ∃ block, scan (image pc bytes) pc bytes.length = some block ∧
    ∀ regs allowed data, ∃ out,
      Runs (actions block) ⟨pc, regs⟩ (List.replicate block.length RETIRE_SUCCESS) ⟨pc, out⟩ ∧
      RV32Memory.run (image pc bytes) allowed block.length ⟨⟨pc, regs⟩, data⟩ =
        some ⟨⟨finish pc block, out⟩, data⟩ ∧
      out 10 = result regs ∧ ∀ reg, temporary reg = false → out reg = regs reg

theorem linked {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) : BodyResult pc bytes (fun regs => invoke regs count 10 source) := by
  obtain ⟨expr, inferred, same⟩ := proof.inferred
  unfold inferImage at inferred
  split at inferred <;> try contradiction
  unfold covers at ok
  cases found : scan (image pc bytes) pc bytes.length with
  | none => simp [found] at ok
  | some block =>
    simp only [found] at ok
    simp [inferExpr, found, Option.bind_eq_some_iff, guard] at inferred
    obtain ⟨valid, rfl⟩ := inferred
    simp only [accepts, Bool.and_eq_true] at valid
    obtain ⟨⟨⟨code, scalarOK⟩, _⟩, _⟩ := valid
    refine ⟨block, found, ?_⟩
    intro regs allowed data
    obtain ⟨ran, frame⟩ := scalar_block code scalarOK regs allowed data
    refine ⟨blockRegs block regs, ?_, ran, same regs, frame⟩
    have eq : block.foldl (update (fun _ => 0)) regs = blockRegs block regs :=
      fold_sound regs _ Expr.input scalarOK
    rw [← eq]
    exact actions_correct pc regs block ok

end LeanNative.RV32Sail
