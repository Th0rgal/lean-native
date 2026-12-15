import FetchExecution
import LeanNative.Semantics.RV32Permissions

set_option autoImplicit false

namespace LeanNative.RV32Sail.Bare

open LeanRV32D LeanRV32D.Functions RV32Leaf RV32Scalar RV32Block RV32Words

theorem signerCompressedOn : profile signerCodeConfig = true := rfl

theorem pairRead {code : Fetch} {pc : UInt32} {low high : UInt8}
    (first : code pc = some low) (second : code (pc + 1) = some high) :
    readBits (physical code) (pc.toBitVec.zeroExtend 34) 2 = some (high.toBitVec ++ low.toBitVec) := by
  rw [read_half]
  simp only [physical, BitVec.zeroExtend, BitVec.setWidth_add _ _ (by decide : 32 ≤ 34),
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 34), BitVec.setWidth_eq]
  change (match code (pc + 1), code pc with
    | some hi, some lo => some (hi.toBitVec ++ lo.toBitVec)
    | _, _ => none) = _
  rw [first, second]

theorem quadRead {code : Fetch} {pc : UInt32} {low second third high : UInt8}
    (b0 : code pc = some low) (b1 : code (pc + 1) = some second)
    (b2 : code (pc + 2) = some third) (b3 : code (pc + 3) = some high) :
    readBits (physical code) (pc.toBitVec.zeroExtend 34) 4 =
      some (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec) := by
  rw [read_word]
  simp only [physical, BitVec.zeroExtend, BitVec.setWidth_add _ _ (by decide : 32 ≤ 34),
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 34), BitVec.setWidth_eq]
  change (match code (pc + 3), code (pc + 2), code (pc + 1), code pc with
    | some four, some three, some two, some one =>
      some (four.toBitVec ++ three.toBitVec ++ two.toBitVec ++ one.toBitVec)
    | _, _, _, _ => none) = _
  rw [b0, b1, b2, b3]

theorem fetchBaseRegion {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (config : RegionConfig napot pmaBase pmaSize) (cOn : profile config = true)
    (handlers : Handlers) {code : Fetch} {pc : UInt32}
    {low second third high : UInt8} (loaded : Loaded code pc [low, second, third, high])
    (full : Scheduler.base (second.toBitVec ++ low.toBitVec) true = true)
    (entry : aligned true pc)
    (lower : StrictPmp.lower napot ≤ pc.toNat) (upper : pc.toNat + 4 ≤ StrictPmp.upper napot) :
    Scheduler.Runs (fetchReplies config (physical code) pc) handlers.fetch
      (.F_Base (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec)) := by
  simp only [Loaded, UInt32.add_assoc, UInt32.reduceAdd] at loaded
  change pc.toNat % 2 = 0 at entry
  have cap : StrictPmp.upper napot ≤ 33554432 := config.state.belowClint
  by_cases wide : pc.toNat % 4 = 0
  · rw [fetchReplies, ite_eq_right (by rw [cOn, wide]; decide +kernel)]
    obtain ⟨valid, alignedPC⟩ := Scheduler.wideProfile pc.toBitVec (profile config) wide
    refine wideTrace _ _ _ _ _ _ config _ _ _ ?_ wide valid alignedPC
      (quadRead loaded.1 loaded.2.1 loaded.2.2.1 loaded.2.2.2.1) ?_
    · unfold Protected.Inside
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
      exact ⟨lower, upper⟩
    · rw [cOn, BitVec.append_assoc (x₁ := high.toBitVec ++ third.toBitVec)]
      change Scheduler.base (BitVec.extractLsb' 0 16
        ((high.toBitVec ++ third.toBitVec) ++ (second.toBitVec ++ low.toBitVec))) true = true
      rw [BitVec.extractLsb'_append_eq_right]; exact full
  · have splitPC : pc.toNat % 4 = 2 := by omega
    obtain ⟨valid, narrow⟩ := Scheduler.splitProfile pc.toBitVec splitPC
    have next : (pc + 2).toNat = pc.toNat + 2 := by
      rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 by rfl, Nat.mod_eq_of_lt (by omega)]
    have last : code (pc + 2 + 1) = some high := by
      rw [UInt32.add_assoc]; exact loaded.2.2.2.1
    have result := splitTrace handlers.walk handlers.guest handlers.fault handlers.device
      handlers.exception handlers.external config (physical code) pc.toBitVec
      (second.toBitVec ++ low.toBitVec) (high.toBitVec ++ third.toBitVec) (cOn ▸ valid) narrow
      (by unfold Protected.Inside; rw [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
          exact ⟨lower, Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 4) _) upper⟩)
      (by unfold Protected.Inside; rw [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
          change StrictPmp.lower napot ≤ (pc + 2).toNat ∧ (pc + 2).toNat + 2 ≤ StrictPmp.upper napot
          constructor <;> omega) entry (by change (pc + 2).toNat % 2 = 0; omega)
      (pairRead loaded.1 loaded.2.1) (pairRead loaded.2.2.1 last) (cOn ▸ full)
    rw [fetchReplies, ite_eq_left (by rw [cOn, splitPC]; rfl),
      BitVec.append_assoc (x₁ := high.toBitVec ++ third.toBitVec)]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using! result

theorem fetchRvc {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (config : RegionConfig napot pmaBase pmaSize) (cOn : profile config = true)
    (handlers : Handlers) {code : Fetch} {pc : UInt32} {low second : UInt8}
    (loaded : Loaded code pc [low, second])
    (widePad : pc.toNat % 4 = 0 →
      pc.toNat + 4 ≤ StrictPmp.upper napot ∧ ∃ third high : UInt8, code (pc + 2) = some third ∧ code (pc + 3) = some high)
    (rvc : Scheduler.base (second.toBitVec ++ low.toBitVec) true = false)
    (entry : aligned true pc)
    (lower : StrictPmp.lower napot ≤ pc.toNat) (upper : pc.toNat + 2 ≤ StrictPmp.upper napot) :
    Scheduler.Runs (rvcFetchReplies config (physical code) pc) handlers.fetch
      (.F_RVC (second.toBitVec ++ low.toBitVec)) := by
  simp only [Loaded] at loaded
  change pc.toNat % 2 = 0 at entry
  by_cases wide : pc.toNat % 4 = 0
  · obtain ⟨upper4, third, high, b2, b3⟩ := widePad wide
    rw [rvcFetchReplies, ite_eq_right (by rw [cOn, wide]; decide +kernel)]
    obtain ⟨valid, alignedPC⟩ := Scheduler.wideProfile pc.toBitVec true wide
    have extract : Sail.BitVec.extractLsb (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec) 15 0 =
        second.toBitVec ++ low.toBitVec := by
      rw [BitVec.append_assoc (x₁ := high.toBitVec ++ third.toBitVec)]
      change BitVec.extractLsb' 0 16 ((high.toBitVec ++ third.toBitVec) ++ (second.toBitVec ++ low.toBitVec)) = _
      rw [BitVec.extractLsb'_append_eq_right]
    have res := rvcWideTrace handlers.walk handlers.guest handlers.fault handlers.device
      handlers.exception handlers.external config (physical code) pc.toBitVec
      (high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec) cOn
      (by unfold Protected.Inside; rw [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
          exact ⟨lower, upper4⟩)
      wide valid alignedPC (quadRead loaded.1 loaded.2.1 b2 b3) (by rw [extract]; exact rvc)
    rwa [extract] at res
  · have splitPC : pc.toNat % 4 = 2 := by omega
    obtain ⟨valid, narrow⟩ := Scheduler.splitProfile pc.toBitVec splitPC
    rw [rvcFetchReplies, ite_eq_left (by rw [cOn, splitPC]; rfl)]
    exact rvcNarrowTrace handlers.walk handlers.guest handlers.fault handlers.device
      handlers.exception handlers.external config (physical code) pc.toBitVec
      (second.toBitVec ++ low.toBitVec) cOn valid narrow
      (by unfold Protected.Inside; rw [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
          exact ⟨lower, upper⟩)
      entry (pairRead loaded.1 loaded.2.1) rvc

theorem prepareHalfRuns (cpu : State) (pending : UInt32) :
    ClockRuns prepareHalf ⟨cpu, pending⟩ () ⟨cpu, cpu.pc + 2⟩ :=
  .read Cell.pc ⟨.PC, rfl⟩ rfl (fun word => do
    writeReg Register.nextPC (Sail.BitVec.addInt word 2)
    pure ()) (.write Cell.pending ⟨.nextPC, rfl⟩ rfl (cpu.pc + 2).toBitVec (fun _ => pure ()) .done)

theorem utypeLui (state : State) (dst : Reg) (imm : BitVec 20) :
    Runs (execute_UTYPE imm (index dst) .LUI) state RETIRE_SUCCESS
      (state.write dst (UInt32.ofBitVec (sign_extend (m := 32) (imm +++ 0x000#12)))) := by
  unfold execute_UTYPE
  apply Runs.bind (Runs.done (value := sign_extend (m := 32) (imm +++ 0x000#12)))
  apply Runs.bind (write state dst _)
  exact .done

theorem jrRuns {compressed : Bool} (cpu : State) (pending : UInt32) (rs1 : Reg)
    (valid : aligned compressed (cpu.read rs1 &&& 0xfffffffe)) :
    ClockRuns (jalrProfile (jumpProfile (RV32Sail.profile compressed))
      (updateProfile (RV32Sail.profile compressed)) 0 (index rs1) (index 0))
      ⟨cpu, pending⟩ RETIRE_SUCCESS ⟨cpu, cpu.read rs1 &&& 0xfffffffe⟩ := by
  have next : ClockRuns (get_next_pc ()) ⟨cpu, pending⟩ pending.toBitVec ⟨cpu, pending⟩ :=
    .read Cell.pending ⟨.nextPC, rfl⟩ rfl (fun word => pure word) .done
  have masked : Sail.BitVec.update ((cpu.read rs1).toBitVec + sign_extend (m := 32) (0#12)) 0 0#1 =
      (cpu.read rs1 &&& 0xfffffffe).toBitVec := by
    change ((0xfffffffe#32 &&& ((cpu.read rs1).toBitVec + 0#32)) ||| 0#32) =
      (cpu.read rs1).toBitVec &&& 0xfffffffe#32
    rw [BitVec.add_zero, BitVec.or_zero, BitVec.and_comm]
  unfold jalrProfile
  apply Effects.bind next
  apply Effects.bind ((read cpu rs1).liftClock pending)
  apply Effects.bind (Effects.done (value := (cpu.read rs1).toBitVec + sign_extend (m := 32) (0#12)))
  rw [masked, jump_aligned (cpu.read rs1 &&& 0xfffffffe) valid]
  have set : ClockRuns (set_next_pc (cpu.read rs1 &&& 0xfffffffe).toBitVec) ⟨cpu, pending⟩ ()
      ⟨cpu, cpu.read rs1 &&& 0xfffffffe⟩ :=
    .write Cell.pending ⟨.nextPC, rfl⟩ rfl _ (fun _ => pure ()) .done
  apply Effects.bind (Effects.bind (next := fun _ => pure RETIRE_SUCCESS) set .done)
  exact .done

theorem jalZeroRuns {compressed : Bool} (cpu : State) (pending : UInt32) (imm : BitVec 21)
    (valid : aligned compressed (cpu.pc + UInt32.ofBitVec (sign_extend (m := 32) imm))) :
    ClockRuns (jalProfile (jumpProfile (RV32Sail.profile compressed)) imm (index 0))
      ⟨cpu, pending⟩ RETIRE_SUCCESS ⟨cpu, cpu.pc + UInt32.ofBitVec (sign_extend (m := 32) imm)⟩ := by
  have next : ClockRuns (get_next_pc ()) ⟨cpu, pending⟩ pending.toBitVec ⟨cpu, pending⟩ :=
    .read Cell.pending ⟨.nextPC, rfl⟩ rfl (fun word => pure word) .done
  have readPC : ClockRuns (readReg Register.PC) ⟨cpu, pending⟩ cpu.pc.toBitVec ⟨cpu, pending⟩ :=
    .read Cell.pc ⟨.PC, rfl⟩ rfl (fun word => pure word) .done
  have doJump : ClockRuns (do let p ← readReg Register.PC; jumpProfile (RV32Sail.profile compressed) (p + sign_extend (m := 32) imm))
      ⟨cpu, pending⟩ RETIRE_SUCCESS ⟨cpu, cpu.pc + UInt32.ofBitVec (sign_extend (m := 32) imm)⟩ := by
    apply Effects.bind readPC
    change ClockRuns (jumpProfile (RV32Sail.profile compressed)
      (cpu.pc + UInt32.ofBitVec (sign_extend (m := 32) imm)).toBitVec) _ _ _
    rw [jump_aligned _ valid]
    exact Effects.bind (.write Cell.pending ⟨.nextPC, rfl⟩ rfl _ (fun _ => pure ()) .done) .done
  unfold jalProfile
  apply Effects.bind next
  apply Effects.bind doJump
  apply Effects.bind ((write cpu 0 pending).liftClock _)
  have same : cpu.write 0 pending = cpu := by simp [State.write]
  rw [same]
  exact .done

theorem btypeZeroRuns {compressed : Bool} (cpu : State) (pending : UInt32)
    (imm : BitVec 13) (rs : Reg) (onEqual : Bool)
    (valid : (decide (cpu.read rs = 0) == onEqual) = true →
      aligned compressed (cpu.pc + UInt32.ofBitVec (sign_extend (m := 32) imm))) :
    ClockRuns (btypeProfile (jumpProfile (RV32Sail.profile compressed)) imm (index 0) (index rs)
      (if onEqual then .BEQ else .BNE)) ⟨cpu, pending⟩ RETIRE_SUCCESS
      ⟨cpu, if (decide (cpu.read rs = 0) == onEqual) then
        cpu.pc + UInt32.ofBitVec (sign_extend (m := 32) imm) else pending⟩ := by
  have z : cpu.read 0 = 0 := rfl
  have eqBit : ((cpu.read rs).toBitVec.toNat == (0 : UInt32).toBitVec.toNat) = decide (cpu.read rs = 0) := by
    cases h : decide (cpu.read rs = 0) with
    | true => rw [of_decide_eq_true h]; rfl
    | false =>
      have ne : cpu.read rs ≠ 0 := of_decide_eq_false h
      cases b : ((cpu.read rs).toBitVec.toNat == (0 : UInt32).toBitVec.toNat) with
      | false => rfl
      | true => exact absurd (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true b))) ne
  have readPC : ClockRuns (readReg Register.PC) ⟨cpu, pending⟩ cpu.pc.toBitVec ⟨cpu, pending⟩ :=
    .read Cell.pc ⟨.PC, rfl⟩ rfl (fun word => pure word) .done
  unfold btypeProfile
  cases onEqual with
  | true =>
    have readCmp : ClockRuns (do let a ← rX_bits (index rs); let b ← rX_bits (index 0); pure (a.toNat == b.toNat))
        ⟨cpu, pending⟩ (decide (cpu.read rs = 0) == true) ⟨cpu, pending⟩ := by
      apply Effects.bind ((read cpu rs).liftClock pending)
      apply Effects.bind ((read cpu 0).liftClock pending)
      rw [z, eqBit]
      cases decide (cpu.read rs = 0) <;> exact .done
    apply Effects.bind readCmp
    cases taken : (decide (cpu.read rs = 0) == true) with
    | false => exact .done
    | true =>
      have ok := valid taken
      apply Effects.bind readPC
      change ClockRuns (jumpProfile (RV32Sail.profile compressed)
        (cpu.pc + UInt32.ofBitVec (sign_extend (m := 32) imm)).toBitVec) _ _ _
      rw [jump_aligned _ ok]
      exact Effects.bind (.write Cell.pending ⟨.nextPC, rfl⟩ rfl _ (fun _ => pure ()) .done) .done
  | false =>
    have readCmp : ClockRuns (do let a ← rX_bits (index rs); let b ← rX_bits (index 0); pure (!(a.toNat == b.toNat)))
        ⟨cpu, pending⟩ (decide (cpu.read rs = 0) == false) ⟨cpu, pending⟩ := by
      apply Effects.bind ((read cpu rs).liftClock pending)
      apply Effects.bind ((read cpu 0).liftClock pending)
      rw [z, eqBit]
      cases decide (cpu.read rs = 0) <;> exact .done
    apply Effects.bind readCmp
    cases taken : (decide (cpu.read rs = 0) == false) with
    | false => exact .done
    | true =>
      have ok := valid taken
      apply Effects.bind readPC
      change ClockRuns (jumpProfile (RV32Sail.profile compressed)
        (cpu.pc + UInt32.ofBitVec (sign_extend (m := 32) imm)).toBitVec) _ _ _
      rw [jump_aligned _ ok]
      exact Effects.bind (.write Cell.pending ⟨.nextPC, rfl⟩ rfl _ (fun _ => pure ()) .done) .done

end LeanNative.RV32Sail.Bare
