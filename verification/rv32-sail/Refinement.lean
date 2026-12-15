import CompressedRefinement

set_option autoImplicit false

namespace LeanNative.RV32Sail.Bare

open LeanRV32D LeanRV32D.Functions RV32Leaf RV32Scalar RV32Block RV32Words

theorem compressedOn : profile fixtureConfig = true := rfl

theorem fetchBase (handlers : Handlers) {code : Fetch} {pc : UInt32}
    {low second third high : UInt8} (loaded : Loaded code pc [low, second, third, high])
    (full : Scheduler.base (second.toBitVec ++ low.toBitVec) true = true)
    (entry : aligned true pc) (lower : 0x20000 ≤ pc.toNat) (upper : pc.toNat + 4 ≤ 0x21000) :
    Scheduler.Runs (fetchReplies fixtureConfig (physical code) pc) handlers.fetch
      (.F_Base (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec)) :=
  fetchBaseRegion fixtureConfig compressedOn handlers loaded full entry lower upper

inductive Maps : Inst → instruction → Prop where
  | alu {inst assign} (found : assign? inst = some assign) (ok : supported assign.action = true) :
      Maps inst (expected assign)
  | ret : Maps (.jalr 0 1 0) (.JALR (0, index 1, index 0))

def CoveredBase (napot : BitVec 32) (code : Fetch) (pc : UInt32) : Prop :=
  aligned true pc ∧ StrictPmp.lower napot ≤ pc.toNat ∧ pc.toNat + 4 ≤ StrictPmp.upper napot ∧
  ∃ low second third high : UInt8, Loaded code pc [low, second, third, high] ∧
    Scheduler.base (second.toBitVec ++ low.toBitVec) true = true ∧
    ∃ inst decoded, fetchInst code pc = some inst ∧ Maps inst decoded ∧
      ∀ tail, decodePrefix decodeProfile tail
        (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec) = pure decoded

def Covered (code : Fetch) (pc : UInt32) : Prop :=
  CoveredBase 0x81ff#32 code pc

def CoveredAny (napot : BitVec 32) (code : Fetch) (pc : UInt32) : Prop :=
  CoveredBase napot code pc ∨ CoveredRvc napot code pc

theorem localALU (cpu : State) {inst : Inst} {assign : Assignment}
    (found : assign? inst = some assign) (ok : supported assign.action = true) :
    execute cpu inst = ⟨cpu.pc + 4, update (fun _ => 0) cpu.regs assign⟩ := by
  cases inst <;> simp only [assign?, Option.some.injEq, reduceCtorEq] at found <;>
    first | contradiction | subst assign; first | rfl | contradiction

theorem refineBaseStep {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (config : RegionConfig napot pmaBase pmaSize) (cOn : profile config = true)
    (handlers : Handlers) (tail : BitVec 32 → SailM instruction) (cTail : BitVec 16 → SailM instruction)
    {code : Fetch} {readable writable : RV32Memory.Writable} {start next : RV32Memory.Machine}
    (covered : CoveredBase napot code start.cpu.pc)
    (ran : RV32Permissions.step code readable writable start = some next) (pending : UInt32) :
    next.data = start.data ∧ RetiresAny config handlers.fetch (physical code) tail cTail 1
      ⟨start.cpu, pending⟩ ⟨next.cpu, next.cpu.pc⟩ := by
  obtain ⟨entry, lower, upper, low, second, third, high, loaded, full, inst, decoded, found, mapped, decode⟩ := covered
  have read := fetchBaseRegion config cOn handlers loaded full entry lower upper
  simp only [RV32Permissions.step, RV32Leaf.step, found, Option.map_some] at ran
  change some ⟨execute start.cpu inst, start.data⟩ = some next at ran
  cases Option.some.inj ran
  refine ⟨rfl, ?_⟩
  cases mapped with
  | alu found ok =>
    rw [localALU start.cpu found ok]
    have dispatched := (dispatch_correct start.cpu.pc start.cpu.regs _ ok).liftClock (start.cpu.pc + 4)
    rw [← execute_expected (profile config) _ ok] at dispatched
    exact .step read (decode _) (prepare _ _) dispatched (commitPC _ _) .done
  | ret =>
    have valid : aligned (profile config) (start.cpu.regs 1 &&& 0xfffffffe) := by
      rw [cOn, aligned, UInt32.toNat_and]
      change ((start.cpu.regs 1).toNat &&& 4294967294) % 2^1 = 0
      rw [Nat.and_mod_two_pow, show 4294967294 % 2^1 = 0 by rfl, Nat.and_zero]
    simp [execute, State.read, State.write]
    exact .step read (decode _) (prepare _ _) (return_correct _ _ valid) (commitPC _ _) .done

theorem refineStepAny {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (config : RegionConfig napot pmaBase pmaSize) (cOn : profile config = true)
    (handlers : Handlers) (tail : BitVec 32 → SailM instruction) (cTail : BitVec 16 → SailM instruction)
    {code : Fetch} {readable writable : RV32Memory.Writable} {start next : RV32Memory.Machine}
    (covered : CoveredAny napot code start.cpu.pc)
    (ran : RV32Permissions.step code readable writable start = some next) (pending : UInt32) :
    next.data = start.data ∧ RetiresAny config handlers.fetch (physical code) tail cTail 1
      ⟨start.cpu, pending⟩ ⟨next.cpu, next.cpu.pc⟩ := by
  rcases covered with base | rvc
  · exact refineBaseStep config cOn handlers tail cTail base ran pending
  · exact refineRvcStep config cOn handlers tail cTail rvc ran pending

theorem refineStep (handlers : Handlers) (tail : BitVec 32 → SailM instruction)
    {code : Fetch} {readable writable : RV32Memory.Writable} {start next : RV32Memory.Machine}
    (covered : Covered code start.cpu.pc) (ran : RV32Permissions.step code readable writable start = some next)
    (pending : UInt32) :
    next.data = start.data ∧ Retires fixtureConfig handlers.fetch (physical code) tail 1
      ⟨start.cpu, pending⟩ ⟨next.cpu, next.cpu.pc⟩ :=
  refineBaseStep fixtureConfig compressedOn handlers tail _ covered ran pending

theorem refineRunAny {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (config : RegionConfig napot pmaBase pmaSize) (cOn : profile config = true)
    (handlers : Handlers) (tail : BitVec 32 → SailM instruction) (cTail : BitVec 16 → SailM instruction)
    {code : Fetch} {readable writable : RV32Memory.Writable} {start final : RV32Memory.Machine}
    {count : Nat} (ran : RV32Permissions.run code readable writable count start = some final)
    (covered : ∀ index, index < count → ∀ state,
      RV32Permissions.run code readable writable index start = some state → CoveredAny napot code state.cpu.pc)
    (pending : UInt32) :
    final.data = start.data ∧ RetiresAny config handlers.fetch (physical code) tail cTail count
      ⟨start.cpu, pending⟩ ⟨final.cpu, if count = 0 then pending else final.cpu.pc⟩ := by
  induction count generalizing start pending with
  | zero =>
    cases Option.some.inj ran
    exact ⟨rfl, .done⟩
  | succ count ih =>
    rw [RV32Permissions.run] at ran
    cases step : RV32Permissions.step code readable writable start with
    | none => rw [step] at ran; contradiction
    | some next =>
      rw [step] at ran
      obtain ⟨same, first⟩ := refineStepAny config cOn handlers tail cTail (covered 0 (by omega) start rfl) step pending
      obtain ⟨unchanged, rest⟩ := ih (start := next) ran (by
        intro index lt state reached
        apply covered (index + 1) (by omega) state
        rw [RV32Permissions.run, step]; exact reached) next.cpu.pc
      have last : (if count = 0 then next.cpu.pc else final.cpu.pc) = final.cpu.pc := by
        split
        · subst count; cases Option.some.inj ran; rfl
        · rfl
      rw [last] at rest
      refine ⟨unchanged.trans same, ?_⟩
      cases first with
      | step read decode prep exec tick done => cases done; exact .step read decode prep exec tick rest
      | rvcStep read decode prep expand exec tick done => cases done; exact .rvcStep read decode prep expand exec tick rest

theorem refineRun (handlers : Handlers) (tail : BitVec 32 → SailM instruction)
    {code : Fetch} {readable writable : RV32Memory.Writable} {start final : RV32Memory.Machine}
    {count : Nat} (ran : RV32Permissions.run code readable writable count start = some final)
    (covered : ∀ index, index < count → ∀ state,
      RV32Permissions.run code readable writable index start = some state → Covered code state.cpu.pc)
    (pending : UInt32) :
    final.data = start.data ∧ Retires fixtureConfig handlers.fetch (physical code) tail count
      ⟨start.cpu, pending⟩ ⟨final.cpu, if count = 0 then pending else final.cpu.pc⟩ :=
  refineRunAny fixtureConfig compressedOn handlers tail _ ran
    (fun index lt state reached => .inl (covered index lt state reached)) pending

def Listing (source : Fetch) : UInt32 → List UInt8 → Prop
  | pc, low :: second :: third :: high :: rest =>
    Scheduler.base (second.toBitVec ++ low.toBitVec) true = true ∧
    let word := high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec
    match fetchInst source pc with
    | none => False
    | some inst => match assign? inst with
      | some assign => supported assign.action = true ∧
        (∀ tail, decodePrefix decodeProfile tail word = pure (expected assign)) ∧
        Listing source (pc + 4) rest
      | none => inst = .jalr 0 1 0 ∧ rest = [] ∧
        ∀ tail, decodePrefix decodeProfile tail word = pure (.JALR (0, index 1, index 0))
  | _, _ => False

theorem listedPrefix {base pc : UInt32} {bytes rest : List UInt8} {code : Fetch}
    (mapped : Loaded code base bytes) (loaded : Loaded code pc rest)
    (listed : Listing (image base bytes) pc rest) (entry : aligned true pc)
    (lower : 0x20000 ≤ pc.toNat) (upper : pc.toNat + rest.length ≤ 0x21000)
    {index : Nat} (lt : index * 4 < rest.length) (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    {readable writable : RV32Memory.Writable} {state : RV32Memory.Machine}
    (ran : RV32Permissions.run code readable writable index ⟨⟨pc, regs⟩, data⟩ = some state) :
    Covered code state.cpu.pc := by
  induction index generalizing pc rest regs
  case' succ index ih => skip
  all_goals
    unfold Listing at listed
    split at listed <;> try contradiction
    rename_i low second third high more
    simp only [List.length_cons] at lt upper
    simp only [Loaded, UInt32.add_assoc, UInt32.reduceAdd] at loaded
    have word : Loaded code pc [low, second, third, high] := by
      simp only [Loaded, UInt32.add_assoc, UInt32.reduceAdd]
      exact ⟨loaded.1, loaded.2.1, loaded.2.2.1, loaded.2.2.2.1, trivial⟩
    obtain ⟨tag, checked⟩ := listed
    dsimp only at checked
    split at checked <;> try contradiction
    rename_i inst localDecode
    have found := fetch_loaded mapped localDecode
    split at checked
    · rename_i assign accepted
      obtain ⟨ok, decoded, later⟩ := checked
      first
      | rw [RV32Permissions.run] at ran
        cases Option.some.inj ran
        change Covered code pc
        exact ⟨entry, lower, by change pc.toNat + 4 ≤ 0x21000; omega, low, second, third, high, word, tag, inst,
          expected assign, found, .alu accepted ok, decoded⟩
      | have next : (pc + 4).toNat = pc.toNat + 4 := by
          rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 by rfl, Nat.mod_eq_of_lt (by omega)]
        have even : aligned true (pc + 4) := by
          change pc.toNat % 2 = 0 at entry
          change (pc + 4).toNat % 2 = 0
          omega
        have step : RV32Permissions.step code readable writable ⟨⟨pc, regs⟩, data⟩ =
            some ⟨⟨pc + 4, update (fun _ => 0) regs assign⟩, data⟩ := by
          simp [RV32Permissions.step, RV32Leaf.step, found, localALU _ accepted ok]
        rw [RV32Permissions.run, step] at ran
        exact ih loaded.2.2.2.2 later even (by omega) (by omega) (by omega)
          (update (fun _ => 0) regs assign) ran
    · obtain ⟨rfl, rfl, decoded⟩ := checked
      first
      | rw [RV32Permissions.run] at ran
        cases Option.some.inj ran
        change Covered code pc
        exact ⟨entry, lower, by change pc.toNat + 4 ≤ 0x21000; omega, low, second, third, high, word, tag, _, _,
          found, .ret, decoded⟩
      | simp only [List.length_nil] at lt; exfalso; omega

def Certificate (pc : UInt32) (bytes : List UInt8) : Prop :=
  aligned true pc ∧ 0x20000 ≤ pc.toNat ∧ pc.toNat + bytes.length ≤ 0x21000 ∧
  Listing (image pc bytes) pc bytes

theorem refineListed (handlers : Handlers) (tail : BitVec 32 → SailM instruction)
    {code : Fetch} {pc : UInt32} {bytes : List UInt8} {steps : Nat}
    (cert : Certificate pc bytes) (loaded : Loaded code pc bytes) (size : 4 * steps ≤ bytes.length)
    {regs : Reg → UInt32} {data : RV32Memory.Bytes} {final : RV32Memory.Machine}
    {readable writable : RV32Memory.Writable}
    (ran : RV32Permissions.run code readable writable steps ⟨⟨pc, regs⟩, data⟩ = some final)
    (pending : UInt32) : final.data = data ∧
    Retires fixtureConfig handlers.fetch (physical code) tail steps
      ⟨⟨pc, regs⟩, pending⟩ ⟨final.cpu, if steps = 0 then pending else final.cpu.pc⟩ := by
  obtain ⟨entry, lower, upper, listed⟩ := cert
  apply refineRun handlers tail ran _ pending
  intro index lt state reached
  exact listedPrefix loaded loaded listed entry lower upper (by omega) regs data reached

theorem splitCertificate : Certificate 0x20002 [0x33, 0x45, 0xb5, 0, 0x67, 0x80, 0, 0] := by
  exact ⟨rfl, by decide +kernel, by decide +kernel, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, fun _ => rfl⟩

macro "rv32_sail_listing" : tactic => `(tactic| (
  refine ⟨rfl, by decide +kernel, by decide +kernel, ?_⟩
  repeat' first | exact fun _ => rfl | refine ⟨rfl, ?_⟩ | refine ⟨fun _ => rfl, ?_⟩))

def DualExecution (pc : UInt32) (bytes : List UInt8) (result : (Reg → UInt32) → UInt32) : Prop :=
  Loaded (image pc bytes) pc bytes ∧ ∃ steps, 0 < steps ∧ bytes.length = 4 * steps ∧
    ∀ code, Loaded code pc bytes → ∀ (regs : Reg → UInt32) pending,
      aligned false (regs 1 &&& 0xfffffffe) → ∃ out,
        let target := regs 1 &&& 0xfffffffe
        (∀ (handlers : Handlers) tail, Retires machineIM handlers.fetch (physical code) tail steps
          ⟨⟨pc, regs⟩, pending⟩ ⟨⟨target, out⟩, target⟩) ∧
        (∀ (handlers : Handlers) tail, Retires fixtureConfig handlers.fetch (physical code) tail steps
          ⟨⟨pc, regs⟩, pending⟩ ⟨⟨target, out⟩, target⟩) ∧
        out 10 = result regs ∧ (∀ reg, temporary reg = false → out reg = regs reg) ∧
        ∀ allowed data, RV32Memory.run code allowed steps ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨target, out⟩, data⟩

theorem Execution.dual {pc : UInt32} {bytes : List UInt8} {result : (Reg → UInt32) → UInt32}
    (checked : Execution pc bytes result) (cert : Certificate pc bytes) : DualExecution pc bytes result := by
  obtain ⟨loaded, block, _, size, run⟩ := checked
  refine ⟨loaded, block.length + 1, Nat.zero_lt_succ _, size, ?_⟩
  intro code mapped regs pending entry
  obtain ⟨out, original, value, frame, localRun⟩ := run code mapped regs pending entry
  refine ⟨out, original, ?_, value, frame, localRun⟩
  intro handlers tail
  have ran := localRun (fun _ => false) (fun _ => 0)
  rw [← RV32Permissions.run_same] at ran
  exact (refineListed handlers tail cert mapped (Nat.le_of_eq size.symm) ran pending).2

end LeanNative.RV32Sail.Bare
