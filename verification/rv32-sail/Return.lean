import Clock

set_option autoImplicit false

namespace LeanNative.RV32Sail

open LeanRV32D LeanRV32D.Functions RV32Leaf RV32Scalar RV32Block RV32Words

noncomputable def profile (compressed : Bool) : extension → SailM Bool
  | .Ext_Zca => pure compressed
  | .Ext_Zicfilp => pure false
  | _ => throw Sail.Error.Exit

private theorem low_zero (target : UInt32) (even : target.toNat % 2 = 0) :
    Sail.BitVec.access target.toBitVec 0 = 0#1 := by
  change BitVec.ofBool (target.toNat.testBit 0) = _
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one, even]
  rfl

private theorem next_zero (target : UInt32) (four : target.toNat % 4 = 0) :
    Sail.BitVec.access target.toBitVec 1 = 0#1 := by
  change BitVec.ofBool (target.toNat.testBit 1) = _
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one, show target.toNat / 2 % 2 = 0 by omega]
  rfl

theorem jump_aligned {compressed : Bool} (target : UInt32) (valid : aligned compressed target) :
    jumpProfile (profile compressed) target.toBitVec = (do
      set_next_pc target.toBitVec
      pure RETIRE_SUCCESS) := by
  have even : target.toNat % 2 = 0 := by cases compressed <;> simp [aligned] at valid <;> omega
  unfold jumpProfile
  rw [low_zero target even]
  cases compressed with
  | false => rw [next_zero target valid]; rfl
  | true =>
    generalize bit_to_bool (Sail.BitVec.access target.toBitVec 1) = bit
    cases bit <;> rfl

noncomputable def ret (compressed : Bool) : SailM ExecutionResult :=
  jalrProfile (jumpProfile (profile compressed)) (updateProfile (profile compressed)) 0 (index 1) (index 0)

private theorem masked (target : BitVec 32) :
    Sail.BitVec.update (target + sign_extend (m := 32) (0#12)) 0 0#1 =
      (UInt32.ofBitVec target &&& 0xfffffffe).toBitVec := by
  change ((0xfffffffe#32 &&& (target + 0#32)) ||| 0#32) = target &&& 0xfffffffe#32
  rw [BitVec.add_zero, BitVec.or_zero, BitVec.and_comm]

theorem return_correct {compressed : Bool} (cpu : State) (pending : UInt32)
    (valid : aligned compressed (cpu.regs 1 &&& 0xfffffffe)) :
    ClockRuns (ret compressed) ⟨cpu, pending⟩ RETIRE_SUCCESS ⟨cpu, cpu.regs 1 &&& 0xfffffffe⟩ := by
  have next : ClockRuns (get_next_pc ()) ⟨cpu, pending⟩ pending.toBitVec ⟨cpu, pending⟩ :=
    .read Cell.pending ⟨.nextPC, rfl⟩ rfl (fun word => pure word) .done
  unfold ret jalrProfile
  apply Effects.bind next
  apply Effects.bind ((read cpu 1).liftClock pending)
  apply Effects.bind (Effects.done (value := (cpu.read 1).toBitVec + sign_extend (m := 32) (0#12)))
  rw [masked]
  have jump := jump_aligned (cpu.regs 1 &&& 0xfffffffe) valid
  change jumpProfile (profile compressed) (UInt32.ofBitVec (cpu.read 1).toBitVec &&& 0xfffffffe).toBitVec = _ at jump
  rw [jump]
  have set : ClockRuns (set_next_pc (cpu.regs 1 &&& 0xfffffffe).toBitVec) ⟨cpu, pending⟩ ()
      ⟨cpu, cpu.regs 1 &&& 0xfffffffe⟩ :=
    .write Cell.pending ⟨.nextPC, rfl⟩ rfl _ (fun _ => pure ()) .done
  apply Effects.bind (Effects.bind (next := fun _ => pure RETIRE_SUCCESS) set .done)
  exact .done

theorem misaligned_jump : jumpProfile (profile false) 2 = (do
    trap (← exception_context (.E_Fetch_Addr_Align ()) 2)) ∧
    jumpProfile (profile true) 2 = (do set_next_pc 2; pure RETIRE_SUCCESS) := by
  exact ⟨rfl, rfl⟩

theorem misaligned_rejected (start final : Machine) :
    ¬ ClockRuns (jumpProfile (profile false) 2) start RETIRE_SUCCESS final := by
  intro claimed
  rw [misaligned_jump.1] at claimed
  have separate (cell : Cell) : cell.port.map Port.name ≠ some .cur_privilege := by
    cases cell with
    | gpr reg => exact (by decide +kernel : ∀ reg : Reg,
        (port reg).map Port.name ≠ some .cur_privilege) reg
    | _ => decide +kernel
  generalize eq : (do trap (← exception_context (.E_Fetch_Addr_Align ()) 2) : SailM ExecutionResult) =
    action at claimed
  cases claimed with
  | read cell slot mapped next rest =>
    have actual := separate cell
    change cell.port = some slot at mapped
    rw [mapped] at actual
    cases slot
    cases eq
    exact actual rfl
  | _ => cases eq

theorem mask_required (pending : UInt32) :
    let cpu : State := ⟨0, fun _ => 5⟩
    ¬ ClockRuns (ret false) ⟨cpu, pending⟩ RETIRE_SUCCESS ⟨cpu, 5⟩ := by
  intro cpu wrong
  have real := return_correct (compressed := false) cpu pending (by unfold aligned cpu; decide +kernel)
  have same := congrArg Machine.pending (Effects.deterministic wrong real).2
  exact absurd same (by decide +kernel)

def endsRet (pc : UInt32) (bytes : List UInt8) : Bool :=
  match scan (image pc bytes) pc bytes.length with
  | none => false
  | some block => decide (fetchInst (image pc bytes) (finish pc block) = some (.jalr 0 1 0))

noncomputable def schedule (compressed : Bool) (block : List Assignment) :
    SailM (List ExecutionResult × ExecutionResult) := do
  let results ← clocked block
  prepareWord
  let status ← ret compressed
  tick_pc ()
  pure (results, status)

def ReturnResult (compressed : Bool) (pc : UInt32) (bytes : List UInt8)
    (result : (Reg → UInt32) → UInt32) : Prop :=
  ∃ block, scan (image pc bytes) pc bytes.length = some block ∧
    fetchInst (image pc bytes) (finish pc block) = some (.jalr 0 1 0) ∧
    ∀ (regs : Reg → UInt32) pending, aligned compressed (regs 1 &&& 0xfffffffe) →
      ∃ out, let target := regs 1 &&& 0xfffffffe
             ClockRuns (schedule compressed block) ⟨⟨pc, regs⟩, pending⟩
               (List.replicate block.length RETIRE_SUCCESS, RETIRE_SUCCESS) ⟨⟨target, out⟩, target⟩ ∧
             out 10 = result regs ∧ (∀ reg, temporary reg = false → out reg = regs reg) ∧
             ∀ fetch, Loaded fetch pc bytes → ∀ allowed data,
               RV32Memory.run fetch allowed (block.length + 1) ⟨⟨pc, regs⟩, data⟩ =
                 some ⟨⟨target, out⟩, data⟩

theorem linked_return {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) (ending : endsRet pc bytes = true) :
    ReturnResult compressed pc bytes (fun regs => invoke regs count 10 source) := by
  obtain ⟨block, found, runs⟩ := linked_clock proof ok
  simp only [endsRet, found, decide_eq_true_eq] at ending
  refine ⟨block, found, ending, ?_⟩
  intro regs pending valid
  obtain ⟨out, ran, _, result, frame⟩ := runs regs pending (fun _ => false) (fun _ => 0)
  have link := frame 1 (by decide)
  refine ⟨out, ?_, result, frame, ?_⟩
  · unfold schedule
    apply Effects.bind ran
    apply Effects.bind (prepare _ _)
    have alignedOut : aligned compressed (out 1 &&& 0xfffffffe) := by rw [link]; exact valid
    apply Effects.bind (return_correct ⟨finish pc block, out⟩ _ alignedOut)
    apply Effects.bind (commitPC _ _)
    simp only [link]
    exact .done
  · intro fetch loaded allowed data
    obtain ⟨actual, again, body, _⟩ := runs regs pending (fun _ => false) data
    have same := (Effects.deterministic again ran).2
    have eq : actual = out := congrArg (fun machine => machine.cpu.regs) same
    subst actual
    apply run_loaded loaded _ allowed
    rw [RV32Memory.run_append body]
    simp [RV32Memory.run, RV32Memory.step, RV32Leaf.step, ending, execute, State.read,
      State.write, link]

end LeanNative.RV32Sail
