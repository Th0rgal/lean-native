import Refinement

set_option autoImplicit false

namespace LeanNative.RV32Sail.Bare

open LeanRV32D LeanRV32D.Functions RV32Leaf RV32Scalar RV32Block RV32Words

theorem mixedListedPrefix {napot : BitVec 32} (cap : StrictPmp.upper napot ≤ 33554432)
    {base pc : UInt32} {bytes rest : List UInt8} {code : Fetch} {steps : Nat}
    (mapped : Loaded code base bytes) (loaded : Loaded code pc rest)
    (listed : MixedListing napot (image base bytes) pc rest steps) (entry : aligned true pc)
    (lower : StrictPmp.lower napot ≤ pc.toNat) (upper : pc.toNat + rest.length ≤ StrictPmp.upper napot)
    {index : Nat} (lt : index < steps) (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    {readable writable : RV32Memory.Writable} {state : RV32Memory.Machine}
    (ran : RV32Permissions.run code readable writable index ⟨⟨pc, regs⟩, data⟩ = some state) :
    CoveredAny napot code state.cpu.pc := by
  induction index generalizing pc rest regs steps with
  | zero =>
    rw [RV32Permissions.run] at ran
    cases Option.some.inj ran
    cases steps with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ steps =>
      cases rest with
      | nil => simp [MixedListing] at listed
      | cons low tail1 =>
        cases tail1 with
        | nil => simp [MixedListing] at listed
        | cons second more =>
          unfold MixedListing at listed
          cases tagH : Scheduler.base (second.toBitVec ++ low.toBitVec) true with
          | false =>
            simp only [tagH, ite_true] at listed
            obtain ⟨pad, ⟨tag, ent⟩, _⟩ := listed
            simp only [Loaded] at loaded
            have halfLoaded : Loaded code pc [low, second] := ⟨loaded.1, loaded.2.1, trivial⟩
            have widePad : pc.toNat % 4 = 0 → pc.toNat + 4 ≤ StrictPmp.upper napot ∧
                ∃ third high : UInt8, code (pc + 2) = some third ∧ code (pc + 3) = some high := by
              intro h4
              obtain ⟨u4, len2⟩ := pad h4
              cases more with
              | nil => simp at len2
              | cons third tail2 =>
                cases tail2 with
                | nil => simp at len2
                | cons high tail3 =>
                  have l2 := loaded.2.2
                  simp only [Loaded, UInt32.add_assoc, UInt32.reduceAdd] at l2
                  exact ⟨u4, third, high, l2.1, l2.2.1⟩
            cases decEq : fetchInst (image base bytes) pc with
            | none => rw [decEq] at ent; exact False.elim ent
            | some inst =>
              rw [decEq] at ent
              obtain ⟨cInst, mRvc, dec⟩ := ent
              change CoveredAny napot code pc
              exact .inr ⟨entry, lower, by simp only [List.length_cons] at upper; omega,
                low, second, halfLoaded, widePad, tag, inst, cInst, fetch_loaded mapped decEq, mRvc, dec⟩
          | true =>
            simp only [tagH, Bool.true_eq_false, ite_false] at listed
            cases more with
            | nil => exact False.elim listed
            | cons third tail2 =>
              cases tail2 with
              | nil => exact False.elim listed
              | cons high tail3 =>
                simp only [Loaded, UInt32.add_assoc, UInt32.reduceAdd] at loaded
                have wordLoaded : Loaded code pc [low, second, third, high] := by
                  simp only [Loaded, UInt32.add_assoc, UInt32.reduceAdd]
                  exact ⟨loaded.1, loaded.2.1, loaded.2.2.1, loaded.2.2.2.1, trivial⟩
                dsimp only at listed
                cases decEq : fetchInst (image base bytes) pc with
                | none => rw [decEq] at listed; exact False.elim listed
                | some inst =>
                  rw [decEq] at listed
                  dsimp only at listed
                  have found := fetch_loaded mapped decEq
                  simp only [List.length_cons] at upper
                  cases aEq : assign? inst with
                  | some assign =>
                    rw [aEq] at listed
                    obtain ⟨ok, decoded, _⟩ := listed
                    change CoveredAny napot code pc
                    exact .inl ⟨entry, lower, by omega, low, second, third, high, wordLoaded, tagH,
                      inst, expected assign, found, .alu aEq ok, decoded⟩
                  | none =>
                    rw [aEq] at listed
                    obtain ⟨rfl, _, _, decoded⟩ := listed
                    change CoveredAny napot code pc
                    exact .inl ⟨entry, lower, by omega, low, second, third, high, wordLoaded, tagH,
                      _, _, found, .ret, decoded⟩
  | succ index ih =>
    cases steps with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ steps =>
      cases rest with
      | nil => simp [MixedListing] at listed
      | cons low tail1 =>
        cases tail1 with
        | nil => simp [MixedListing] at listed
        | cons second more =>
          unfold MixedListing at listed
          cases tagH : Scheduler.base (second.toBitVec ++ low.toBitVec) true with
          | false =>
            simp only [tagH, ite_true] at listed
            obtain ⟨_, ⟨_, ent⟩, tailCond⟩ := listed
            cases decEq : fetchInst (image base bytes) pc with
            | none => rw [decEq] at ent; exact False.elim ent
            | some inst =>
              rw [decEq] at ent tailCond
              dsimp only at ent tailCond
              obtain ⟨cInst, mRvc, _⟩ := ent
              have found := fetch_loaded mapped decEq
              have lin : isLinearRvc inst := by
                cases inst with
                | jr _ => exfalso; obtain ⟨h0, _⟩ := tailCond; subst h0; exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ lt)
                | jump _ => exact tailCond
                | equality _ _ _ _ _ => exact tailCond
                | _ => exact True.intro
              have nextCpu : execute ⟨pc, regs⟩ inst = ⟨pc + 2, (execute ⟨pc, regs⟩ inst).regs⟩ := by
                have hpc := rvcNextPC ⟨pc, regs⟩ mRvc lin
                cases h : execute ⟨pc, regs⟩ inst
                rw [h] at hpc; simp only at hpc; subst hpc; rfl
              have step : RV32Permissions.step code readable writable ⟨⟨pc, regs⟩, data⟩ =
                  some ⟨⟨pc + 2, (execute ⟨pc, regs⟩ inst).regs⟩, data⟩ := by
                unfold RV32Permissions.step RV32Leaf.step
                rw [found, Option.map_some, nextCpu]
                rfl
              rw [RV32Permissions.run, step] at ran
              simp only [List.length_cons] at upper
              have nextNat : (pc + 2).toNat = pc.toNat + 2 := by
                rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 by rfl, Nat.mod_eq_of_lt (by omega)]
              have even : aligned true (pc + 2) := by
                change pc.toNat % 2 = 0 at entry
                change (pc + 2).toNat % 2 = 0
                omega
              have nextListing : MixedListing napot (image base bytes) (pc + 2) more steps := by
                cases inst <;> first | exact tailCond | (exfalso; exact lin)
              simp only [Loaded, UInt32.add_assoc, UInt32.reduceAdd] at loaded
              exact ih loaded.2.2 nextListing even (by omega) (by omega) (by omega) _ ran
          | true =>
            simp only [tagH, Bool.true_eq_false, ite_false] at listed
            cases more with
            | nil => exact False.elim listed
            | cons third tail2 =>
              cases tail2 with
              | nil => exact False.elim listed
              | cons high tail3 =>
                dsimp only at listed
                cases decEq : fetchInst (image base bytes) pc with
                | none => rw [decEq] at listed; exact False.elim listed
                | some inst =>
                  rw [decEq] at listed
                  dsimp only at listed
                  have found := fetch_loaded mapped decEq
                  cases aEq : assign? inst with
                  | some assign =>
                    rw [aEq] at listed
                    obtain ⟨ok, _, later⟩ := listed
                    simp only [List.length_cons] at upper
                    have nextNat : (pc + 4).toNat = pc.toNat + 4 := by
                      rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 by rfl, Nat.mod_eq_of_lt (by omega)]
                    have even : aligned true (pc + 4) := by
                      change pc.toNat % 2 = 0 at entry
                      change (pc + 4).toNat % 2 = 0
                      omega
                    have step : RV32Permissions.step code readable writable ⟨⟨pc, regs⟩, data⟩ =
                        some ⟨⟨pc + 4, update (fun _ => 0) regs assign⟩, data⟩ := by
                      simp [RV32Permissions.step, RV32Leaf.step, found, localALU _ aEq ok]
                    rw [RV32Permissions.run, step] at ran
                    simp only [Loaded, UInt32.add_assoc, UInt32.reduceAdd] at loaded
                    exact ih loaded.2.2.2.2 later even (by omega) (by omega) (by omega) _ ran
                  | none =>
                    rw [aEq] at listed
                    obtain ⟨_, h0, _, _⟩ := listed
                    subst h0
                    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ lt))

theorem refineMixedListed {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (config : RegionConfig napot pmaBase pmaSize) (cOn : profile config = true)
    (handlers : Handlers) (tail : BitVec 32 → SailM instruction) (cTail : BitVec 16 → SailM instruction)
    {code : Fetch} {pc : UInt32} {bytes : List UInt8} {steps : Nat}
    (cert : MixedCertificate config pc bytes steps) (loaded : Loaded code pc bytes)
    {regs : Reg → UInt32} {data : RV32Memory.Bytes} {final : RV32Memory.Machine}
    {readable writable : RV32Memory.Writable}
    (ran : RV32Permissions.run code readable writable steps ⟨⟨pc, regs⟩, data⟩ = some final)
    (pending : UInt32) : final.data = data ∧
    RetiresAny config handlers.fetch (physical code) tail cTail steps
      ⟨⟨pc, regs⟩, pending⟩ ⟨final.cpu, if steps = 0 then pending else final.cpu.pc⟩ := by
  obtain ⟨entry, lower, upper, listed⟩ := cert
  apply refineRunAny config cOn handlers tail cTail ran _ pending
  intro index lt state reached
  exact mixedListedPrefix config.state.belowClint loaded loaded listed entry lower upper lt regs data reached

/-- Positive kernel-checked mixed-width RV32C + RV32I certificate in signer code range `[0x10000, 0x20000)`.
    Layout at `0x10026`:
    - `0x10026`: `c.mv a0, a1` (`0x852e` -> `[0x2e, 0x85]`)
    - `0x10028`: `c.li a2, 7` (`0x461d` -> `[0x1d, 0x46]`)
    - `0x1002a`: `c.slli a2, 1` (`0x0606` -> `[0x06, 0x06]`)
    - `0x1002c`: `xor a0, a0, a2` (32-bit RV32I `0x00c54533` -> `[0x33, 0x45, 0xc5, 0x00]`)
    - `0x10030`: `c.addi a0, 1` (`0x0505` -> `[0x05, 0x05]`)
    - `0x10032`: `c.jr ra` (`0x8082` -> `[0x82, 0x80]`) -/
def signerMixedBytes : List UInt8 :=
  [0x2e, 0x85, 0x1d, 0x46, 0x06, 0x06, 0x33, 0x45, 0xc5, 0x00, 0x05, 0x05, 0x82, 0x80]

theorem signerMixedCertificate : MixedCertificate signerCodeConfig 0x10026 signerMixedBytes 6 := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, ?_⟩
  refine ⟨fun h => absurd h (by decide +kernel), ⟨rfl, ⟨.C_MV (index 10, index 11), MapsRvc.mv, fun _ => rfl⟩⟩, ?_⟩
  refine ⟨fun _ => ⟨by decide +kernel, by decide +kernel⟩,
    ⟨rfl, ⟨.C_LI (7#6, index 12), MapsRvc.li (dst := 12) (imm := 7#6), fun _ => rfl⟩⟩, ?_⟩
  refine ⟨fun h => absurd h (by decide +kernel),
    ⟨rfl, ⟨.C_SLLI (BitVec.ofNat 6 1, index 12), MapsRvc.slli (shamt := 1), fun _ => rfl⟩⟩, ?_⟩
  refine ⟨rfl, fun _ => rfl, ?_⟩
  refine ⟨fun _ => ⟨by decide +kernel, by decide +kernel⟩,
    ⟨rfl, ⟨.C_ADDI (1#6, index 10), MapsRvc.addi (dst := 10) (imm := 1#6), fun _ => rfl⟩⟩, ?_⟩
  refine ⟨fun h => absurd h (by decide +kernel),
    ⟨rfl, ⟨.C_JR (index 1), MapsRvc.jr, fun _ => rfl⟩⟩, ⟨rfl, .inl rfl⟩⟩

theorem signerMixedRetires (handlers : Handlers) (tail : BitVec 32 → SailM instruction)
    (cTail : BitVec 16 → SailM instruction) {code : Fetch} (loaded : Loaded code 0x10026 signerMixedBytes)
    (regs : Reg → UInt32) (pending : UInt32) :
    let outVal := (regs 11 ^^^ 14) + 1
    ∃ out, out 10 = outVal ∧
      RetiresAny signerCodeConfig handlers.fetch (physical code) tail cTail 6
        ⟨⟨0x10026, regs⟩, pending⟩ ⟨⟨regs 1 &&& 0xfffffffe, out⟩, regs 1 &&& 0xfffffffe⟩ := by
  have f0 : fetchInst code 0x10026 = some (.compact .add 10 0 11) :=
    fetch_loaded loaded (by decide +kernel)
  have f1 : fetchInst code 0x10028 = some (.li 12 7) :=
    fetch_loaded loaded (by decide +kernel)
  have f2 : fetchInst code 0x1002a = some (.cshift true 12 1) :=
    fetch_loaded loaded (by decide +kernel)
  have f3 : fetchInst code 0x1002c = some (.alu .xor 10 10 12) :=
    fetch_loaded loaded (by decide +kernel)
  have f4 : fetchInst code 0x10030 = some (.addi 10 1) :=
    fetch_loaded loaded (by decide +kernel)
  have f5 : fetchInst code 0x10032 = some (.jr 1) :=
    fetch_loaded loaded (by decide +kernel)
  let s1 := execute ⟨0x10026, regs⟩ (.compact .add 10 0 11)
  let s2 := execute s1 (.li 12 7)
  let s3 := execute s2 (.cshift true 12 1)
  let s4 := execute s3 (.alu .xor 10 10 12)
  let s5 := execute s4 (.addi 10 1)
  let s6 := execute s5 (.jr 1)
  have stepOf : ∀ {st : State} {inst : Inst}, fetchInst code st.pc = some inst →
      RV32Permissions.step code (fun _ => false) (fun _ => false) ⟨st, fun _ => 0⟩ =
        some ⟨execute st inst, fun _ => 0⟩ := fun h => by
    simp [RV32Permissions.step, RV32Leaf.step, h]
  have hRun : RV32Permissions.run code (fun _ => false) (fun _ => false) 6 ⟨⟨0x10026, regs⟩, fun _ => 0⟩ =
      some ⟨s6, fun _ => 0⟩ := by
    have p1 : s1.pc = 0x10028 := rfl
    have p2 : s2.pc = 0x1002a := rfl
    have p3 : s3.pc = 0x1002c := rfl
    have p4 : s4.pc = 0x10030 := rfl
    have p5 : s5.pc = 0x10032 := rfl
    rw [RV32Permissions.run, stepOf f0]; change RV32Permissions.run code _ _ 5 ⟨s1, _⟩ = _
    rw [RV32Permissions.run, stepOf (p1 ▸ f1)]; change RV32Permissions.run code _ _ 4 ⟨s2, _⟩ = _
    rw [RV32Permissions.run, stepOf (p2 ▸ f2)]; change RV32Permissions.run code _ _ 3 ⟨s3, _⟩ = _
    rw [RV32Permissions.run, stepOf (p3 ▸ f3)]; change RV32Permissions.run code _ _ 2 ⟨s4, _⟩ = _
    rw [RV32Permissions.run, stepOf (p4 ▸ f4)]; change RV32Permissions.run code _ _ 1 ⟨s5, _⟩ = _
    rw [RV32Permissions.run, stepOf (p5 ▸ f5)]; rfl
  have hPc : s6.pc = regs 1 &&& 0xfffffffe := by
    simp [s6, s5, s4, s3, s2, s1, execute, State.write, State.read]
  have hVal : s6.regs 10 = (regs 11 ^^^ 14) + 1 := by
    have zeroAdd : (0 : UInt32) + regs 11 = regs 11 :=
      UInt32.eq_of_toBitVec_eq (BitVec.zero_add (regs 11).toBitVec)
    simp [s6, s5, s4, s3, s2, s1, execute, State.write, State.read, Op.eval, zeroAdd]
  refine ⟨s6.regs, hVal, ?_⟩
  have ret := (refineMixedListed signerCodeConfig signerCompressedOn handlers tail cTail
    signerMixedCertificate loaded hRun pending).2
  have s6Eq : s6 = ⟨regs 1 &&& 0xfffffffe, s6.regs⟩ := by
    cases h : s6
    rw [h] at hPc
    simp only at hPc
    subst hPc
    rfl
  rw [s6Eq] at ret
  exact ret

/-- Negative control 1: odd/misaligned PC rejected by `MixedCertificate`. -/
theorem negative_odd_pc : ¬ MixedCertificate signerCodeConfig 0x10027 signerMixedBytes 6 := by
  intro ⟨entry, _⟩
  exact absurd entry (by unfold aligned; decide +kernel)

/-- Negative control 2: address `0x20000` is outside `signerCodeConfig` (`[0x10000, 0x20000)`). -/
theorem negative_signer_upper_bound : ¬ MixedCertificate signerCodeConfig 0x20000 [0x82, 0x80] 1 := by
  intro ⟨_, _, upper, _⟩
  exact absurd upper (by decide +kernel)

/-- Negative control 3: PMP denies non-executable fetch in `[0x10000, 0x20000)` under signer NAPOT `0x5fff#32`. -/
theorem negative_pmp_signer_nonexec :
    StrictPmp.FirstEntry (Vector.replicate 64 0x98#8) (Vector.replicate 64 0x5fff#32)
      (some (.E_Fetch_Access_Fault ()))
      (StrictPmp.pmpCheck (.Physaddr 0x10026#34) 2 (.InstructionFetch ()) .User) :=
  StrictPmp.deny .User (Vector.replicate 64 0x98#8) (Vector.replicate 64 0x5fff#32)
    0x10026#34 2 rfl (.inl rfl) (by decide) (by decide)

/-- Negative control 4: non-executable PMA denies fetch in `[0x10000, 0x20000)`. -/
theorem negative_pma_nonexec :
    StrictPma.ReadsRegions [StrictPma.signerSegment (StrictPma.code false)] StrictPma.fault
      (StrictPma.fetch 0x10026#34 2) :=
  StrictPma.segmentDeny 0x10000#64 0x10000#64 (StrictPma.code false) [] 0x10026#34 2
    (by decide) (.inl rfl) (by decide) (by decide) rfl

/-- Negative control 5: PMA rejects out-of-range fetch at `0x20000` under signer segment `[0x10000, 0x20000)`. -/
theorem negative_pma_signer_oob :
    StrictPma.ReadsRegions [StrictPma.signerSegment (StrictPma.code true)] StrictPma.fault
      (StrictPma.fetch 0x20000#34 2) :=
  StrictPma.miss _ _ _ (by rfl)

end LeanNative.RV32Sail.Bare
