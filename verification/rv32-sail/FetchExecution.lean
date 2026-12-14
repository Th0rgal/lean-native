import ScheduledMemory
import SchedulerProfile

set_option autoImplicit false

namespace LeanNative.RV32Sail.Bare

open LeanRV32D LeanRV32D.Functions RV32Leaf RV32Scalar RV32Block RV32Words

def machineIM : Config := { fixtureConfig with isa := 0x40141129, mode := .inl rfl }

theorem noCompressed : profile machineIM = false := rfl

def physical (code : Fetch) : Physical := fun address => code (UInt32.ofBitVec (address.setWidth 32))

def replies (memory : Physical) (pc : UInt32) :=
  header machineIM pc.toBitVec ++ dataTrace memory machineIM pc.toBitVec 4 ++
    [Scheduler.reg .misa machineIM.isa]

def fetchReplies (config : Config) (memory : Physical) (pc : UInt32) :=
  if profile config && pc.toNat % 4 == 2 then
    header config pc.toBitVec ++ dataTrace memory config pc.toBitVec 2 ++
      [Scheduler.reg .misa config.isa, Scheduler.reg .PC pc.toBitVec, Scheduler.reg .PC pc.toBitVec] ++
      dataTrace memory config (Sail.BitVec.addInt pc.toBitVec 2) 2
  else header config pc.toBitVec ++ dataTrace memory config pc.toBitVec 4 ++ [Scheduler.reg .misa config.isa]

inductive Retires (config : Config) (action : SailM FetchResult) (memory : Physical)
    (tail : BitVec 32 → SailM instruction) : Nat → Machine → Machine → Prop where
  | done {state} : Retires config action memory tail 0 state state
  | step {count state prepared executed next final word inst}
      (read : Scheduler.Runs (fetchReplies config memory state.cpu.pc) action (.F_Base word))
      (decode : decodePrefix decodeProfile (tail word) word = pure inst)
      (preparePC : ClockRuns prepareWord state () prepared)
      (execute : ClockRuns (executeDecoded (profile config) inst) prepared RETIRE_SUCCESS executed)
      (tick : ClockRuns (tick_pc ()) executed () next)
      (rest : Retires config action memory tail count next final) :
      Retires config action memory tail (count + 1) state final

structure Handlers where
  walk : BareFetch.Walk
  guest : BareFetch.Guest
  fault : BareFetch.Fault
  device : Device
  exception : Scheduler.Fault
  external : Scheduler.External

abbrev Handlers.fetch (handlers : Handlers) := scheduled handlers.walk handlers.guest handlers.fault
  handlers.device handlers.exception handlers.external

theorem fetchLoaded (handlers : Handlers) {code : Fetch} {pc : UInt32} {rest : List UInt8}
    {low second third high : UInt8} (loaded : Loaded code pc (low :: second :: third :: high :: rest))
    (entry : aligned false pc) (lower : 0x20000 ≤ pc.toNat) (upper : pc.toNat + 4 ≤ 0x21000) :
    Scheduler.Runs (replies (physical code) pc) handlers.fetch
      (.F_Base (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec)) ∧
    Loaded code (pc + 4) rest := by
  simp only [Loaded, UInt32.add_assoc, UInt32.reduceAdd] at loaded
  have align : pc.toBitVec.toNat % 4 = 0 := entry
  obtain ⟨valid, wide⟩ := Scheduler.wideProfile _ (profile machineIM) align
  refine ⟨wideTrace _ _ _ _ _ _ machineIM (physical code) pc.toBitVec _ ?_ align valid wide ?_ ?_,
    loaded.2.2.2.2⟩
  · unfold Protected.Inside
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
    exact ⟨lower, upper⟩
  · rw [read_word]
    simp only [physical, BitVec.zeroExtend, BitVec.setWidth_add _ _ (by decide : 32 ≤ 34),
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 34), BitVec.setWidth_eq]
    change (match code (pc + 3), code (pc + 2), code (pc + 1), code pc with
      | some fourth, some three, some two, some one =>
        some (fourth.toBitVec ++ three.toBitVec ++ two.toBitVec ++ one.toBitVec)
      | _, _, _, _ => none) = _
    rw [loaded.1, loaded.2.1, loaded.2.2.1, loaded.2.2.2.1]
  · simp [Scheduler.base, noCompressed]

theorem runBlock (handlers : Handlers) (tail : BitVec 32 → SailM instruction)
    {code : Fetch} {pc : UInt32} {bytes : List UInt8} (block : List Assignment)
    (loaded : Loaded code pc bytes) (matched : Matches block bytes)
    (ok : block.all (fun assign => supported assign.action) = true)
    (entry : aligned false pc) (lower : 0x20000 ≤ pc.toNat) (upper : pc.toNat + bytes.length ≤ 0x21000)
    (regs : Reg → UInt32) (pending : UInt32)
    (valid : aligned false (block.foldl (update (fun _ => 0)) regs 1 &&& 0xfffffffe)) :
    let out := block.foldl (update (fun _ => 0)) regs
    let target := out 1 &&& 0xfffffffe
    Retires machineIM handlers.fetch (physical code) tail (block.length + 1) ⟨⟨pc, regs⟩, pending⟩
      ⟨⟨target, out⟩, target⟩ := by
  induction block generalizing pc regs pending bytes with
  | nil =>
    unfold Matches at matched
    split at matched <;> try contradiction
    obtain ⟨read, _⟩ := fetchLoaded handlers loaded entry lower upper
    exact .step read (matched.2 _) (prepare _ _) (return_correct _ _ valid) (commitPC _ _) .done
  | cons head rest ih =>
    unfold Matches at matched
    split at matched <;> try contradiction
    rename_i same
    cases same
    simp only [List.length_cons] at upper
    obtain ⟨read, more⟩ := fetchLoaded handlers loaded entry lower (by omega)
    obtain ⟨first, others⟩ := Bool.and_eq_true_iff.mp ok
    have next : (pc + 4).toNat = pc.toNat + 4 := by
      rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 by rfl, Nat.mod_eq_of_lt (by omega)]
    have alignedNext : aligned false (pc + 4) := by
      change pc.toNat % 4 = 0 at entry
      change (pc + 4).toNat % 4 = 0
      rw [next]; omega
    have dispatched := (dispatch_correct pc regs head first).liftClock (pc + 4)
    rw [← execute_expected (profile machineIM) head first] at dispatched
    exact .step read (matched.2.1 _) (prepare _ _) dispatched (commitPC _ _)
      (ih more matched.2.2 others alignedNext (by omega) (by omega) _ _ valid)

def Execution (pc : UInt32) (bytes : List UInt8) (result : (Reg → UInt32) → UInt32) : Prop :=
  Loaded (image pc bytes) pc bytes ∧
  ∃ block, scan (image pc bytes) pc bytes.length = some block ∧ bytes.length = 4 * (block.length + 1) ∧
    ∀ code, Loaded code pc bytes → ∀ (regs : Reg → UInt32) pending,
      aligned (profile machineIM) (regs 1 &&& 0xfffffffe) → ∃ out,
        let target := regs 1 &&& 0xfffffffe
        (∀ (handlers : Handlers) tail, Retires machineIM handlers.fetch (physical code) tail (block.length + 1)
          ⟨⟨pc, regs⟩, pending⟩ ⟨⟨target, out⟩, target⟩) ∧
        out 10 = result regs ∧ (∀ reg, temporary reg = false → out reg = regs reg) ∧
        ∀ allowed data, RV32Memory.run code allowed (block.length + 1) ⟨⟨pc, regs⟩, data⟩ =
          some ⟨⟨target, out⟩, data⟩

theorem execution {pc : UInt32} {bytes : List UInt8} {count : Nat} {source : WordFn count}
    (proof : Validated false pc bytes count source) (ok : covers pc bytes = true)
    (ending : endsRet pc bytes = true) (mapped : MappedWords pc bytes)
    (lower : 0x20000 ≤ pc.toNat) (upper : pc.toNat + bytes.length ≤ 0x21000) :
    Execution pc bytes (fun regs => invoke regs count 10 source) := by
  obtain ⟨block, found, runs⟩ := linked_clock proof ok
  simp only [MappedWords, covers, found] at mapped ok
  refine ⟨image_loaded (by omega), block, found, Protected.byte_count mapped, ?_⟩
  intro code loaded regs pending valid
  obtain ⟨out, clock, _, result, frame⟩ := runs regs pending (fun _ => false) (fun _ => 0)
  have same := congrArg (fun state => state.cpu.regs)
    (Effects.deterministic clock (clocked_correct pc pending regs block ok)).2
  change out = block.foldl (update (fun _ => 0)) regs at same
  have link := frame 1 (by decide)
  refine ⟨out, ?_, result, frame, ?_⟩
  · intro handlers tail
    rw [← link, same] at valid ⊢
    exact runBlock handlers tail block loaded mapped ok proof.entry lower upper regs pending valid
  · intro allowed data
    obtain ⟨other, again, body, _⟩ := runs regs pending (fun _ => false) data
    have eq : other = out := congrArg (fun state => state.cpu.regs) (Effects.deterministic again clock).2
    subst other
    have retInst : fetchInst (image pc bytes) (finish pc block) = some (.jalr 0 1 0) := by
      simpa [endsRet, found] using ending
    apply run_loaded loaded _ allowed
    rw [RV32Memory.run_append body]
    simp [RV32Memory.run, RV32Memory.step, RV32Leaf.step, retInst, execute, State.read, State.write, link]

theorem replyUnique {α : Type} {trace : List Scheduler.Reply} {action : SailM α} {left right : α}
    (first : Scheduler.Runs trace action left) (second : Scheduler.Runs trace action right) : left = right := by
  induction first with
  | done => cases second; rfl
  | step _ ih => cases second; exact ih (by assumption)

theorem Retires.deterministic {config : Config} {action : SailM FetchResult} {memory : Physical}
    {tail : BitVec 32 → SailM instruction} {count : Nat} {initial left right : Machine}
    (first : Retires config action memory tail count initial left)
    (second : Retires config action memory tail count initial right) : left = right := by
  induction first generalizing right with
  | done => cases second; rfl
  | step read decoded prep executed tick _ ih =>
    cases second with
    | step read' decoded' prep' executed' tick' rest =>
      cases FetchResult.F_Base.inj (replyUnique read read')
      rw [decoded] at decoded'
      cases decoded'
      cases (Effects.deterministic prep prep').2
      cases (Effects.deterministic executed executed').2
      cases (Effects.deterministic tick tick').2
      exact ih rest

def rejecting : Handlers :=
  ⟨fun _ _ _ _ _ => throw Sail.Error.Exit, fun _ _ => throw Sail.Error.Exit,
   fun _ _ _ _ _ => throw Sail.Error.Exit, fun _ _ _ => throw Sail.Error.Exit,
   fun _ _ => throw Sail.Error.Exit, fun _ => throw Sail.Error.Exit⟩

theorem Execution.agree {pc : UInt32} {bytes : List UInt8} {left right : (Reg → UInt32) → UInt32}
    (first : Execution pc bytes left) (second : Execution pc bytes right)
    (regs : Reg → UInt32) (valid : aligned false (regs 1 &&& 0xfffffffe)) : left regs = right regs := by
  obtain ⟨loaded, block, found, _, run⟩ := first
  obtain ⟨_, other, again, _, replay⟩ := second
  rw [found] at again
  cases again
  obtain ⟨_, good, lhs, _⟩ := run _ loaded regs 0 valid
  obtain ⟨_, bad, rhs, _⟩ := replay _ loaded regs 0 valid
  let reject : BitVec 32 → SailM instruction := fun _ => throw Sail.Error.Exit
  have same := Retires.deterministic (good rejecting reject) (bad rejecting reject)
  exact lhs.symm.trans ((congrArg (fun state => state.cpu.regs 10) same).trans rhs)

end LeanNative.RV32Sail.Bare
