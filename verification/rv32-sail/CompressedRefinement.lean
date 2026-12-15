import CompressedExec

set_option autoImplicit false

namespace LeanNative.RV32Sail.Bare

open LeanRV32D LeanRV32D.Functions RV32Leaf RV32Scalar RV32Block RV32Words

def creg (r : cregidx) : Reg :=
  match r with
  | .Cregidx bits => ⟨8 + bits.toNat, by have := bits.isLt; omega⟩

theorem creg_index (r : cregidx) : creg2reg_idx r = index (creg r) := by
  cases r with
  | Cregidx bits =>
    have all : ∀ n : Fin 8, creg2reg_idx (.Cregidx (BitVec.ofFin n)) = index (creg (.Cregidx (BitVec.ofFin n))) := by
      repeat refine Fin.forall_fin_succ.mpr ⟨rfl, ?_⟩
      exact Fin.forall_fin_zero.mpr trivial
    have eq : BitVec.ofFin bits.toFin = bits := BitVec.ofFin_toFin bits
    rw [← eq]
    exact all bits.toFin

inductive MapsRvc : Inst → instruction → Prop where
  | addi {dst : Reg} {imm : BitVec 6} :
      MapsRvc (.addi dst (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 12) imm)))) (.C_ADDI (imm, index dst))
  | li {dst : Reg} {imm : BitVec 6} :
      MapsRvc (.li dst (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 12) imm)))) (.C_LI (imm, index dst))
  | addi16sp {imm : BitVec 6} :
      MapsRvc (.addi 2 (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 12) (imm +++ 0x0#4))))) (.C_ADDI16SP imm)
  | lui {dst : Reg} {imm : BitVec 6} :
      MapsRvc (.li dst (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 20) imm +++ 0x000#12)))) (.C_LUI (imm, index dst))
  | srli {dst : cregidx} {shamt : Fin 32} :
      MapsRvc (.cshift false (creg dst) shamt) (.C_SRLI (BitVec.ofNat 6 shamt.val, dst))
  | slli {dst : Reg} {shamt : Fin 32} :
      MapsRvc (.cshift true dst shamt) (.C_SLLI (BitVec.ofNat 6 shamt.val, index dst))
  | candi {dst : cregidx} {imm : BitVec 6} :
      MapsRvc (.candi (creg dst) (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 12) imm)))) (.C_ANDI (imm, dst))
  | sub {dst rhs : cregidx} :
      MapsRvc (.compact .sub (creg dst) (creg dst) (creg rhs)) (.C_SUB (dst, rhs))
  | xor {dst rhs : cregidx} :
      MapsRvc (.compact .xor (creg dst) (creg dst) (creg rhs)) (.C_XOR (dst, rhs))
  | or {dst rhs : cregidx} :
      MapsRvc (.compact .or (creg dst) (creg dst) (creg rhs)) (.C_OR (dst, rhs))
  | and {dst rhs : cregidx} :
      MapsRvc (.compact .and (creg dst) (creg dst) (creg rhs)) (.C_AND (dst, rhs))
  | mv {dst rhs : Reg} :
      MapsRvc (.compact .add dst 0 rhs) (.C_MV (index dst, index rhs))
  | add {dst rhs : Reg} :
      MapsRvc (.compact .add dst dst rhs) (.C_ADD (index dst, index rhs))
  | jr {src : Reg} :
      MapsRvc (.jr src) (.C_JR (index src))
  | j {imm : BitVec 11} :
      MapsRvc (.jump (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 21) (imm +++ 0#1))))) (.C_J imm)
  | beqz {rs : cregidx} {imm : BitVec 8} :
      MapsRvc (.equality true true (creg rs) 0
        (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 13) (imm +++ 0#1))))) (.C_BEQZ (imm, rs))
  | bnez {rs : cregidx} {imm : BitVec 8} :
      MapsRvc (.equality true false (creg rs) 0
        (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := 13) (imm +++ 0#1))))) (.C_BNEZ (imm, rs))

private theorem maskedEven (word : UInt32) : aligned true (word &&& 0xfffffffe) := by
  rw [aligned, UInt32.toNat_and]
  change (word.toNat &&& 4294967294) % 2^1 = 0
  rw [Nat.and_mod_two_pow, show 4294967294 % 2^1 = 0 by rfl, Nat.and_zero]

private theorem signExtendMod2 {m n : Nat} (hm : 0 < m) (hn : 0 < n) (x : BitVec m) (even : x.toNat % 2 = 0) :
    (BitVec.signExtend n x).toNat % 2 = 0 := by
  unfold BitVec.signExtend
  rw [BitVec.toNat_ofInt]
  have hdvd : (2 : Int) ∣ x.toInt := by
    unfold BitVec.toInt
    split
    · exact Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero even)
    · exact Int.dvd_sub (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero even))
        (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hm))
  have h2 : (2 : Int) ∣ (2 ^ n : Nat) := Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hn)
  have hrem : (2 : Int) ∣ x.toInt % (2 ^ n : Nat) := by
    have hmul : (2 : Int) ∣ (2 ^ n : Nat) * (x.toInt / (2 ^ n : Nat)) := Int.dvd_trans h2 (Int.dvd_mul_right _ _)
    have hsub := Int.dvd_sub hdvd hmul
    have sub_eq : x.toInt - (2 ^ n : Nat) * (x.toInt / (2 ^ n : Nat)) = x.toInt % (2 ^ n : Nat) := by
      have := congrArg (fun t : Int => t - ((2 ^ n : Nat) : Int) * (x.toInt / ((2 ^ n : Nat) : Int)))
        (Int.emod_add_mul_ediv x.toInt (2 ^ n : Nat)).symm
      simpa only [Int.add_sub_cancel] using this
    rwa [sub_eq] at hsub
  have hnn : 0 ≤ x.toInt % (2 ^ n : Nat) := Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos n)))
  have hnat : (2 : Int) ∣ ((x.toInt % (2 ^ n : Nat)).toNat : Int) := by rw [Int.toNat_of_nonneg hnn]; exact hrem
  exact Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hnat)

private theorem signExtendEven {w n : Nat} (pos : 0 < n) (imm : BitVec w) :
    (BitVec.signExtend 32 (BitVec.signExtend n (imm ++ 0#1))).toNat % 2 = 0 := by
  have base : (imm ++ 0#1).toNat % 2 = 0 := by
    rw [BitVec.toNat_append]
    change (imm.toNat <<< 1 ||| 0) % 2 = 0
    rw [Nat.or_zero, Nat.shiftLeft_eq]
    exact Nat.mul_mod_left imm.toNat 2
  exact signExtendMod2 pos (by decide) _ (signExtendMod2 (Nat.zero_lt_succ w) pos _ base)

private theorem rvcJumpAligned {w n : Nat} (pos : 0 < n) (pc : UInt32) (even : aligned true pc) (imm : BitVec w) :
    aligned true (pc + UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := n) (imm +++ 0#1)))) := by
  have offsetEven : (UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := n) (imm +++ 0#1)))).toNat % 2 = 0 :=
    signExtendEven pos imm
  change pc.toNat % 2 = 0 at even
  change (pc + UInt32.ofBitVec (sign_extend (m := 32) (sign_extend (m := n) (imm +++ 0#1)))).toNat % 2 = 0
  rw [UInt32.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^32), Nat.add_mod, even, offsetEven]

private theorem state_write_pc (cpu : State) (dst : Reg) (v : UInt32) :
    ({ cpu.write dst v with pc := cpu.pc } : State) = cpu.write dst v := by cases cpu; rfl

theorem executeRvc {inst : Inst} {cInst : instruction} (mapped : MapsRvc inst cInst)
    (cpu : State) (even : aligned true cpu.pc) :
    ∃ baseInst, executeCompressed cInst = .ExecuteAs baseInst ∧
      ClockRuns (executeDecoded true baseInst) ⟨cpu, cpu.pc + 2⟩ RETIRE_SUCCESS
        ⟨{ execute cpu inst with pc := cpu.pc }, (execute cpu inst).pc⟩ := by
  cases mapped with
  | addi => exact ⟨_, rfl, by simpa [execute, executeDecoded, Op.eval, state_write_pc] using (immediate .add cpu _ _ _).liftClock (cpu.pc + 2)⟩
  | li =>
    refine ⟨_, rfl, ?_⟩
    have zeroAdd : ∀ x : UInt32, 0 + x = x := fun x => UInt32.eq_of_toBitVec_eq (BitVec.zero_add x.toBitVec)
    change ClockRuns (execute_ITYPE _ (index 0) _ .ADDI) _ _ _
    simpa [execute, executeDecoded, Op.eval, State.read, zeroAdd, state_write_pc] using (immediate .add cpu _ 0 _).liftClock (cpu.pc + 2)
  | addi16sp =>
    refine ⟨_, rfl, ?_⟩
    change ClockRuns (execute_ITYPE _ (index 2) (index 2) .ADDI) _ _ _
    simpa [execute, executeDecoded, Op.eval, state_write_pc] using (immediate .add cpu 2 2 _).liftClock (cpu.pc + 2)
  | lui => exact ⟨_, rfl, by simpa [execute, executeDecoded, state_write_pc] using (utypeLui cpu _ _).liftClock (cpu.pc + 2)⟩
  | srli => exact ⟨_, rfl, by simp only [execute, executeDecoded, creg_index, state_write_pc]; exact (shifts cpu _ _ _).2.liftClock (cpu.pc + 2)⟩
  | slli => exact ⟨_, rfl, by simp only [execute, executeDecoded, state_write_pc]; exact (shifts cpu _ _ _).1.liftClock (cpu.pc + 2)⟩
  | candi => exact ⟨_, rfl, by simp only [execute, executeDecoded, creg_index, state_write_pc]; simpa [Op.eval] using (immediate .and cpu _ _ _).liftClock (cpu.pc + 2)⟩
  | sub => exact ⟨_, rfl, by simp only [execute, executeDecoded, creg_index, state_write_pc]; exact (binary .sub cpu _ _ _).liftClock (cpu.pc + 2)⟩
  | xor => exact ⟨_, rfl, by simp only [execute, executeDecoded, creg_index, state_write_pc]; exact (binary .xor cpu _ _ _).liftClock (cpu.pc + 2)⟩
  | or => exact ⟨_, rfl, by simp only [execute, executeDecoded, creg_index, state_write_pc]; exact (binary .or cpu _ _ _).liftClock (cpu.pc + 2)⟩
  | and => exact ⟨_, rfl, by simp only [execute, executeDecoded, creg_index, state_write_pc]; exact (binary .and cpu _ _ _).liftClock (cpu.pc + 2)⟩
  | mv =>
    refine ⟨_, rfl, ?_⟩
    change ClockRuns (execute_RTYPE _ (index 0) _ .ADD) _ _ _
    simpa [execute, executeDecoded, state_write_pc] using (binary .add cpu _ 0 _).liftClock (cpu.pc + 2)
  | add => exact ⟨_, rfl, by simpa [execute, executeDecoded, state_write_pc] using (binary .add cpu _ _ _).liftClock (cpu.pc + 2)⟩
  | jr =>
    refine ⟨_, rfl, ?_⟩
    change ClockRuns (jalrProfile _ _ 0 _ (index 0)) _ _ _
    simpa [execute, executeDecoded] using jrRuns (compressed := true) cpu (cpu.pc + 2) _ (maskedEven _)
  | @j imm =>
    refine ⟨_, rfl, ?_⟩
    change ClockRuns (jalProfile _ _ (index 0)) _ _ _
    simpa [execute, executeDecoded] using jalZeroRuns (compressed := true) cpu (cpu.pc + 2) _ (rvcJumpAligned (by decide) cpu.pc even imm)
  | @beqz rs imm =>
    refine ⟨_, rfl, ?_⟩
    have run := btypeZeroRuns (compressed := true) cpu (cpu.pc + 2) (sign_extend (m := 13) (imm +++ 0#1))
      (creg rs) true (fun _ => rvcJumpAligned (by decide) cpu.pc even imm)
    change ClockRuns (btypeProfile _ _ (index 0) _ .BEQ) _ _ _
    rw [creg_index]
    have z : cpu.read 0 = 0 := rfl
    have sameCpu : ({ cpu with pc := cpu.pc } : State) = cpu := by cases cpu; rfl
    by_cases h : cpu.read (creg rs) = 0 <;> simpa [execute, z, h, sameCpu] using run
  | @bnez rs imm =>
    refine ⟨_, rfl, ?_⟩
    have run := btypeZeroRuns (compressed := true) cpu (cpu.pc + 2) (sign_extend (m := 13) (imm +++ 0#1))
      (creg rs) false (fun _ => rvcJumpAligned (by decide) cpu.pc even imm)
    change ClockRuns (btypeProfile _ _ (index 0) _ .BNE) _ _ _
    rw [creg_index]
    have z : cpu.read 0 = 0 := rfl
    have sameCpu : ({ cpu with pc := cpu.pc } : State) = cpu := by cases cpu; rfl
    by_cases h : cpu.read (creg rs) = 0 <;> simpa [execute, z, h, sameCpu] using run

def CoveredRvc (napot : BitVec 32) (code : Fetch) (pc : UInt32) : Prop :=
  aligned true pc ∧ StrictPmp.lower napot ≤ pc.toNat ∧ pc.toNat + 2 ≤ StrictPmp.upper napot ∧
  ∃ low second : UInt8, Loaded code pc [low, second] ∧
    (pc.toNat % 4 = 0 → pc.toNat + 4 ≤ StrictPmp.upper napot ∧
      ∃ third high : UInt8, code (pc + 2) = some third ∧ code (pc + 3) = some high) ∧
    Scheduler.base (second.toBitVec ++ low.toBitVec) true = false ∧
    ∃ inst cInst, fetchInst code pc = some inst ∧ MapsRvc inst cInst ∧
      ∀ tail, decodeCompressedPrefix (rvcDecodeProfile true) tail (second.toBitVec ++ low.toBitVec) = pure cInst

theorem refineRvcStep {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (config : RegionConfig napot pmaBase pmaSize) (cOn : profile config = true)
    (handlers : Handlers) (tail : BitVec 32 → SailM instruction) (cTail : BitVec 16 → SailM instruction)
    {code : Fetch} {readable writable : RV32Memory.Writable} {start next : RV32Memory.Machine}
    (covered : CoveredRvc napot code start.cpu.pc)
    (ran : RV32Permissions.step code readable writable start = some next) (pending : UInt32) :
    next.data = start.data ∧ RetiresAny config handlers.fetch (physical code) tail cTail 1
      ⟨start.cpu, pending⟩ ⟨next.cpu, next.cpu.pc⟩ := by
  obtain ⟨entry, lower, upper, low, second, loaded, widePad, tag, inst, cInst, found, mapped, dec⟩ := covered
  have read := fetchRvc config cOn handlers loaded widePad tag entry lower upper
  simp only [RV32Permissions.step, RV32Leaf.step, found, Option.map_some] at ran
  change some ⟨execute start.cpu inst, start.data⟩ = some next at ran
  cases Option.some.inj ran
  obtain ⟨baseInst, expand, exec⟩ := executeRvc mapped start.cpu entry
  have execCfg : ClockRuns (executeDecoded (profile config) baseInst) ⟨start.cpu, start.cpu.pc + 2⟩
      RETIRE_SUCCESS ⟨{ execute start.cpu inst with pc := start.cpu.pc }, (execute start.cpu inst).pc⟩ := by
    rw [cOn]; exact exec
  have decCfg : decodeCompressedPrefix (rvcDecodeProfile (profile config))
      (cTail (second.toBitVec ++ low.toBitVec)) (second.toBitVec ++ low.toBitVec) =
      pure cInst := by rw [cOn]; exact dec _
  have commit : ClockRuns (tick_pc ()) ⟨{ execute start.cpu inst with pc := start.cpu.pc }, (execute start.cpu inst).pc⟩
      () ⟨execute start.cpu inst, (execute start.cpu inst).pc⟩ := by
    simpa only [] using commitPC { execute start.cpu inst with pc := start.cpu.pc } (execute start.cpu inst).pc
  exact ⟨rfl, .rvcStep read decCfg (prepareHalfRuns start.cpu pending) expand execCfg commit .done⟩

def rvcWidth (inst : Inst) : Bool :=
  match inst with
  | .compact .. | .li .. | .addi .. | .cshift .. | .candi .. | .jump .. | .jr .. => true
  | .equality true .. => true
  | _ => false

def isLinearRvc : Inst → Prop
  | .jr _ | .jump _ | .equality .. => False
  | _ => True

theorem rvcNextPC (cpu : State) {inst : Inst} {cInst : instruction} (mapped : MapsRvc inst cInst)
    (linear : isLinearRvc inst) : (execute cpu inst).pc = cpu.pc + 2 := by
  cases mapped <;> first | rfl | exact False.elim linear

def MixedEntry (source : Fetch) (pc : UInt32) (low second : UInt8) : Prop :=
  let half := second.toBitVec ++ low.toBitVec
  Scheduler.base half true = false ∧
  match fetchInst source pc with
  | none => False
  | some inst => ∃ cInst, MapsRvc inst cInst ∧
      (∀ tail, decodeCompressedPrefix (rvcDecodeProfile true) tail half = pure cInst)

def MixedListing (napot : BitVec 32) (source : Fetch) : UInt32 → List UInt8 → Nat → Prop
  | _, [], 0 => True
  | pc, low :: second :: rest, steps + 1 =>
    if Scheduler.base (second.toBitVec ++ low.toBitVec) true = false then
      (pc.toNat % 4 = 0 → pc.toNat + 4 ≤ StrictPmp.upper napot ∧ 2 ≤ rest.length) ∧
      MixedEntry source pc low second ∧
      match fetchInst source pc with
      | some (.jr _) => steps = 0 ∧ (rest = [] ∨ rest.length = 2)
      | some (.jump _) | some (.equality ..) => False
      | some _ => MixedListing napot source (pc + 2) rest steps
      | none => False
    else match rest with
      | third :: high :: more =>
        let word := high.toBitVec ++ third.toBitVec ++ second.toBitVec ++ low.toBitVec
        match fetchInst source pc with
        | none => False
        | some inst => match assign? inst with
          | some assign => supported assign.action = true ∧
            (∀ tail, decodePrefix decodeProfile tail word = pure (expected assign)) ∧
            MixedListing napot source (pc + 4) more steps
          | none => inst = .jalr 0 1 0 ∧ steps = 0 ∧ more = [] ∧
            ∀ tail, decodePrefix decodeProfile tail word = pure (.JALR (0, index 1, index 0))
      | _ => False
  | _, _, _ => False

def MixedCertificate {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (_config : RegionConfig napot pmaBase pmaSize) (pc : UInt32) (bytes : List UInt8) (steps : Nat) : Prop :=
  aligned true pc ∧ StrictPmp.lower napot ≤ pc.toNat ∧ pc.toNat + bytes.length ≤ StrictPmp.upper napot ∧
  MixedListing napot (image pc bytes) pc bytes steps

end LeanNative.RV32Sail.Bare
