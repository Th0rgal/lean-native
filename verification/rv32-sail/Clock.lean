import Body

set_option autoImplicit false

namespace LeanNative.RV32Sail

open LeanRV32D LeanRV32D.Functions RV32Leaf RV32Block RV32Scalar RV32Words Sail.ArchSem

structure Machine where
  cpu : State
  pending : UInt32

inductive Cell where
  | gpr (reg : Reg)
  | pc
  | pending

def Cell.port : Cell → Option Port
  | .gpr reg => RV32Sail.port reg
  | .pc => some ⟨.PC, rfl⟩
  | .pending => some ⟨.nextPC, rfl⟩

def Machine.read (machine : Machine) : Cell → UInt32
  | .gpr reg => machine.cpu.read reg
  | .pc => machine.cpu.pc
  | .pending => machine.pending

def Machine.write (machine : Machine) (value : UInt32) : Cell → Machine
  | .gpr reg => { machine with cpu := machine.cpu.write reg value }
  | .pc => { machine with cpu.pc := value }
  | .pending => { machine with pending := value }

theorem Cell.unique (left right : Cell) (same : left.port.map Port.name = right.port.map Port.name) :
    left = right := by
  have separate : ∀ reg : Reg, (RV32Sail.port reg).map Port.name ≠ some .PC ∧
      (RV32Sail.port reg).map Port.name ≠ some .nextPC := by decide +kernel
  cases left <;> cases right <;> try rfl
  · exact congrArg Cell.gpr (distinct _ _ same)
  · exact absurd same (separate _).1
  · exact absurd same (separate _).2
  · exact absurd same.symm (separate _).1
  · contradiction
  · exact absurd same.symm (separate _).2
  · contradiction

def clockBank : Bank Machine Cell :=
  ⟨Cell.port, Machine.read, fun machine cell value => machine.write value cell, Cell.unique⟩

abbrev ClockRuns {α : Type} := @Effects Machine Cell clockBank α

theorem Runs.liftClock {α : Type} {state final : State} {value : α} {action : SailM α}
    (proof : Runs action state value final) (pending : UInt32) :
    ClockRuns action ⟨state, pending⟩ value ⟨final, pending⟩ := by
  induction proof with
  | done => exact .done
  | read reg slot mapped next _ ih => exact .read (Cell.gpr reg) slot mapped next ih
  | write reg slot mapped word next _ ih => exact .write (Cell.gpr reg) slot mapped word next ih

theorem prepare (cpu : State) (pending : UInt32) :
    ClockRuns prepareWord ⟨cpu, pending⟩ () ⟨cpu, cpu.pc + 4⟩ := by
  exact .read Cell.pc ⟨.PC, rfl⟩ rfl (fun word => do
    writeReg Register.nextPC (Sail.BitVec.addInt word 4)
    pure ()) (.write Cell.pending ⟨.nextPC, rfl⟩ rfl (cpu.pc + 4).toBitVec (fun _ => pure ()) .done)

theorem commitPC (cpu : State) (pending : UInt32) :
    ClockRuns (tick_pc ()) ⟨cpu, pending⟩ () ⟨{ cpu with pc := pending }, pending⟩ := by
  exact .read Cell.pending ⟨.nextPC, rfl⟩ rfl (fun word => do
    writeReg Register.PC word
    pure (pc_write_callback (← readReg Register.PC)))
    (.write Cell.pc ⟨.PC, rfl⟩ rfl pending.toBitVec (fun _ => do
      pure (pc_write_callback (← readReg Register.PC)))
      (.read Cell.pc ⟨.PC, rfl⟩ rfl (fun word => pure (pc_write_callback word)) .done))

noncomputable def clocked : List Assignment → SailM (List ExecutionResult)
  | [] => pure []
  | assign :: rest => do
    prepareWord
    let result ← dispatch assign
    tick_pc ()
    let results ← clocked rest
    pure (result :: results)

def lastPending (pc pending : UInt32) (block : List Assignment) : UInt32 :=
  if block.isEmpty then pending else finish pc block

theorem clocked_correct (pc pending : UInt32) (regs : Reg → UInt32) (block : List Assignment)
    (ok : block.all (fun assign => supported assign.action) = true) :
    ClockRuns (clocked block) ⟨⟨pc, regs⟩, pending⟩ (List.replicate block.length RETIRE_SUCCESS)
      ⟨⟨finish pc block, block.foldl (update (fun _ => 0)) regs⟩, lastPending pc pending block⟩ := by
  induction block generalizing pc pending regs with
  | nil => exact .done
  | cons head tail ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
    change supported head.action = true at first
    have size : width head.action = 4 := by
      cases act : head.action <;> rw [act] at first <;> try rfl
      case binary short op left right => cases short <;> first | rfl | contradiction
      all_goals contradiction
    have next : finish pc (head :: tail) = finish (pc + 4) tail := by
      simp only [finish, List.foldl_cons, size]
    have last : lastPending pc pending (head :: tail) = lastPending (pc + 4) (pc + 4) tail := by
      unfold lastPending
      rw [next]
      cases tail <;> rfl
    rw [clocked, List.length_cons, List.replicate_succ, List.foldl_cons, next, last]
    apply Effects.bind (prepare ⟨pc, regs⟩ pending)
    apply Effects.bind ((dispatch_correct pc regs head first).liftClock (pc + 4))
    apply Effects.bind (commitPC _ _)
    apply Effects.bind (ih _ _ _ rest)
    exact .done

theorem wrong_stride (regs : Reg → UInt32) (pending : UInt32) (final : Machine)
    (wrong : final.cpu.pc = 0xfffffffe) :
    ¬ ClockRuns (clocked [⟨10, .binary false .xor 10 11⟩]) ⟨⟨0xfffffffc, regs⟩, pending⟩
      [RETIRE_SUCCESS] final := by
  intro claimed
  have real := clocked_correct 0xfffffffc pending regs [⟨10, .binary false .xor 10 11⟩] rfl
  have same := (Effects.deterministic claimed real).2
  have wrapped : final.cpu.pc = 0 := congrArg (fun machine => machine.cpu.pc) same
  exact absurd (wrapped.symm.trans wrong) (by decide +kernel)

def ClockResult (pc : UInt32) (bytes : List UInt8) (result : (Reg → UInt32) → UInt32) : Prop :=
  ∃ block, scan (image pc bytes) pc bytes.length = some block ∧
    ∀ regs pending allowed data, ∃ out,
      ClockRuns (clocked block) ⟨⟨pc, regs⟩, pending⟩ (List.replicate block.length RETIRE_SUCCESS)
        ⟨⟨finish pc block, out⟩, lastPending pc pending block⟩ ∧
      RV32Memory.run (image pc bytes) allowed block.length ⟨⟨pc, regs⟩, data⟩ =
        some ⟨⟨finish pc block, out⟩, data⟩ ∧
      out 10 = result regs ∧ ∀ reg, temporary reg = false → out reg = regs reg

theorem linked_clock {compressed : Bool} {pc : UInt32} {bytes : List UInt8}
    {count : Nat} {source : WordFn count} (proof : Validated compressed pc bytes count source)
    (ok : covers pc bytes = true) : ClockResult pc bytes (fun regs => invoke regs count 10 source) := by
  obtain ⟨block, found, runs⟩ := linked proof ok
  unfold covers at ok
  rw [found] at ok
  refine ⟨block, found, ?_⟩
  intro regs pending allowed data
  obtain ⟨out, ran, localRun, result, frame⟩ := runs regs allowed data
  refine ⟨out, ?_, localRun, result, frame⟩
  have eq := (Effects.deterministic ran (actions_correct pc regs block ok)).2
  rw [show out = _ from congrArg State.regs eq]
  exact clocked_correct pc pending regs block ok

end LeanNative.RV32Sail
