import SignerStep
import LeanNative.Semantics.RV32MappedPermissions
import LeanNative.Semantics.RV32SymEval

set_option autoImplicit false

namespace LeanNative.RV32Sail.SignerSail

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions LeanRV32D.Functions.CtrlMem
open RV32Leaf RV32Scalar RV32Memory RV32Permissions

private theorem or_shift_eq_add (k a b : Nat) (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = a + 2 ^ k * b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  cases Nat.decLt i k with
  | isTrue hlt =>
    have hge : ¬(k ≤ i) := Nat.not_le_of_lt hlt
    simp only [hge, decide_false, Bool.false_and, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have h2 : 2 ∣ 2 ^ (k - i) * b := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
      rw [hm, Nat.pow_succ', Nat.mul_assoc]; exact Nat.dvd_mul_right 2 _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h2, Nat.add_zero, Nat.mod_mod]
  | isFalse hlt =>
    have hge : k ≤ i := Nat.le_of_not_lt hlt
    have hza : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
    simp only [hge, decide_true, Bool.true_and, hza, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hge]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ k) b, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem load_eq_halfwords (b0 b1 b2 b3 : UInt8) :
    ({ toBitVec := b3.toBitVec +++ b2.toBitVec +++ b1.toBitVec +++ b0.toBitVec } : UInt32) =
    UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * (b2.toNat + 256 * b3.toNat)) := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  apply UInt32.toNat_inj.mp
  change (b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec).toNat =
    (b0.toNat + 256 * b1.toNat + 65536 * (b2.toNat + 256 * b3.toNat)) % 4294967296
  simp only [BitVec.toNat_append, UInt8.toNat_toBitVec]
  rw [Nat.or_comm (b3.toNat <<< 8) b2.toNat, or_shift_eq_add 8 b2.toNat b3.toNat (by omega)]
  rw [Nat.or_comm ((b2.toNat + 2 ^ 8 * b3.toNat) <<< 8) b1.toNat,
      or_shift_eq_add 8 b1.toNat (b2.toNat + 2 ^ 8 * b3.toNat) (by omega)]
  rw [Nat.or_comm ((b1.toNat + 2 ^ 8 * (b2.toNat + 2 ^ 8 * b3.toNat)) <<< 8) b0.toNat,
      or_shift_eq_add 8 b0.toNat (b1.toNat + 2 ^ 8 * (b2.toNat + 2 ^ 8 * b3.toNat)) (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem readOnlyWord_backed {rom : Fetch} {writable : Writable} {roBase roSize : BitVec 64}
    {data : Bytes} {addr word : UInt32}
    (fit : roBase.toNat + roSize.toNat ≤ 33554432)
    (rb : RomBounds rom writable roBase roSize) (backed : RomBacked rom data)
    (hro : readOnlyWord rom writable addr = some word) :
    addr.toNat % 4 = 0 ∧ roBase.toNat ≤ addr.toNat ∧ addr.toNat + 4 ≤ roBase.toNat + roSize.toNat ∧
      RV32Word.load data addr = word := by
  unfold readOnlyWord at hro
  cases hwa : wordAllowed (fun p => !writable p) addr with
  | false => simp [hwa, guard, failure] at hro
  | true =>
    cases hlo : halfword rom addr with
    | none => simp [hwa, guard, hlo] at hro
    | some lo =>
      cases hhi : halfword rom (addr + 2) with
      | none => simp [hwa, guard, hlo, hhi] at hro
      | some hi =>
        rw [hwa, hlo, hhi] at hro; dsimp only [guard, pure, bind, Option.bind] at hro; cases hro
        unfold halfword at hlo hhi
        cases r0 : rom addr with
        | none => simp [r0] at hlo
        | some b0 =>
          cases r1 : rom (addr + 1) with
          | none => simp [r0, r1] at hlo
          | some b1 =>
            cases r2 : rom (addr + 2) with
            | none => simp [r2] at hhi
            | some b2 =>
              cases r3 : rom (addr + 2 + 1) with
              | none => simp [r2, r3] at hhi
              | some b3 =>
                rw [r0, r1] at hlo; cases hlo
                rw [r2, r3] at hhi; cases hhi
                rw [UInt32.add_assoc] at r3; change rom (addr + 3) = some b3 at r3
                simp only [wordAllowed, Bool.and_eq_true] at hwa
                have hAl : addr.toNat % 4 = 0 := Nat.eq_of_beq_eq_true hwa.1.1.1.1
                have h0 := rb.roProtect addr (by simp [r0])
                have h3 := rb.roProtect (addr + 3) (by simp [r3])
                have hnoWrap : (addr + 3).toNat = addr.toNat + 3 := by
                  rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 by rfl, Nat.mod_eq_of_lt (by omega)]
                refine ⟨hAl, h0.2.1, by omega, ?_⟩
                unfold RV32Word.load
                rw [backed _ _ r0, backed _ _ r1, backed _ _ r2, backed _ _ r3]
                exact load_eq_halfwords b0 b1 b2 b3

private theorem compactAt_mod {code : Fetch} {pc : UInt32} {b0 b1 : UInt8} {load : Load}
    (r0 : code pc = some b0) (r1 : code (pc + 1) = some b1) (hcp : compactAt code pc = some load) :
    (b0.toNat + 256 * b1.toNat) % 4 = 0 := by
  unfold compactAt halfword at hcp; rw [r0, r1] at hcp
  by_cases hp : pc.toNat % 2 = 0
  · by_cases hq : (b0.toNat + 256 * b1.toNat) % 4 = 0 ∧ (b0.toNat + 256 * b1.toNat) / 8192 = 2
    · exact hq.1
    · simp [hp, hq, guard, failure] at hcp
  · simp [hp, guard, failure] at hcp

private theorem stackAt_mod {code : Fetch} {pc : UInt32} {b0 b1 : UInt8} {op : StackOp}
    (r0 : code pc = some b0) (r1 : code (pc + 1) = some b1) (hst : stackAt code pc = some op) :
    (b0.toNat + 256 * b1.toNat) % 4 = 2 := by
  unfold stackAt halfword at hst; rw [r0, r1] at hst
  by_cases hp : pc.toNat % 2 = 0
  · by_cases hq : (b0.toNat + 256 * b1.toNat) % 4 = 2
    · exact hq
    · simp [hp, hq, guard, failure] at hst
  · simp [hp, guard, failure] at hst

theorem refine_mappedStep {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (codeCfg : Bare.RegionConfig napot pmaBase pmaSize) (cOn : Bare.profile codeCfg = true)
    (handlers : Bare.Handlers) {wBase wSize roBase roSize : BitVec 64}
    {readable writable : Writable}
    (rCov : ReadCover (Bare.toSysConfig codeCfg) readable)
    (wReg : DataMem.DataRegion (Bare.toSysConfig codeCfg) wBase wSize true)
    (wPin : ∀ a : UInt32, writable a = true → wBase.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ wBase.toNat + wSize.toNat)
    (roReg : DataMem.DataRegion (Bare.toSysConfig codeCfg) roBase roSize false)
    (hooks : DataMem.BusHooks) (tail : BitVec 32 → SailM instruction) (cTail : BitVec 16 → SailM instruction)
    {code rom : Fetch} (rb : RomBounds rom writable roBase roSize)
    {start next : RV32Memory.Machine} (backed : RomBacked rom start.data)
    (covered : CoveredAt napot code start.cpu.pc)
    (ran : RV32Permissions.mappedStep code rom readable writable start = some next) (pending : UInt32) :
    Step codeCfg handlers.fetch (Bare.physical code) hooks tail cTail
      (⟨start.cpu, pending⟩, start.data) (⟨next.cpu, next.cpu.pc⟩, next.data) := by
  unfold RV32Permissions.mappedStep at ran
  cases hs : RV32Permissions.step code readable writable start with
  | some n' =>
    rw [hs] at ran; cases ran
    exact refine_step codeCfg cOn handlers rCov wReg wPin hooks tail cTail covered hs pending
  | none =>
    rw [hs] at ran
    cases hcp : compactAt code start.cpu.pc with
    | none => simp [hcp] at ran
    | some load =>
      cases hro : readOnlyWord rom writable (load.address start.cpu) with
      | none => simp [hcp, hro] at ran
      | some word =>
        dsimp only at ran; rw [hcp] at ran; dsimp only [bind, Option.bind] at ran; rw [hro] at ran; cases ran
        rcases covered with baseCov | rvcCov
        · obtain ⟨_, _, _, b0, b1, _, _, loaded, tag, _⟩ := baseCov
          simp only [Loaded] at loaded
          have h0 := compactAt_mod loaded.1 loaded.2.1 hcp
          have hmod : (Sail.BitVec.extractLsb (b1.toBitVec ++ b0.toBitVec) 1 0).toNat = 0 := by
            change (b1.toBitVec ++ b0.toBitVec).toNat >>> 0 % 4 = 0
            rw [Nat.shiftRight_zero, BitVec.toNat_append, UInt8.toNat_toBitVec, UInt8.toNat_toBitVec,
              Nat.shiftLeft_eq, show 2 ^ 8 = 256 by rfl, Nat.or_mod_two_pow (n := 2),
              Nat.mul_mod, show 256 % 4 = 0 by rfl, Nat.mul_zero, Nat.zero_mod, Nat.zero_or]
            change b0.toNat % 4 = 0
            rw [Nat.add_mod, show 256 * b1.toNat = 4 * (64 * b1.toNat) from Nat.mul_assoc 4 64 b1.toNat,
              Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod] at h0
            exact h0
          unfold Scheduler.base at tag
          change !((!((Sail.BitVec.extractLsb (b1.toBitVec ++ b0.toBitVec) 1 0).toNat == 3)) && true) = true at tag
          rw [hmod] at tag; cases tag
        · obtain ⟨entry, lo, hi, b0, b1, loaded, widePad, tag, cInst, kind, dec⟩ := rvcCov
          have hfetch := Bare.fetchRvc codeCfg cOn handlers loaded widePad tag entry lo hi
          have decCfg : decodeCompressedPrefix (rvcDecodeProfile (Bare.profile codeCfg))
              (cTail (b1.toBitVec ++ b0.toBitVec)) (b1.toBitVec ++ b0.toBitVec) = pure cInst := by
            rw [cOn]; exact dec _
          rcases kind with ⟨inst, found, _⟩ | stackKind
          · unfold RV32Permissions.step RV32Leaf.step at hs; rw [found] at hs; cases hs
          · cases stackKind with
            | lwsp _ _ decStk =>
              simp only [Loaded] at loaded
              have h0 := compactAt_mod loaded.1 loaded.2.1 hcp
              have h2 := stackAt_mod loaded.1 loaded.2.1 decStk
              rw [h0] at h2; cases h2
            | swsp _ _ decStk =>
              simp only [Loaded] at loaded
              have h0 := compactAt_mod loaded.1 loaded.2.1 hcp
              have h2 := stackAt_mod loaded.1 loaded.2.1 decStk
              rw [h0] at h2; cases h2
            | @clw rs1 rd uimm _ _ _ _ _ decClw =>
              rw [decClw] at hcp; cases Option.some.inj hcp
              obtain ⟨hAl, hLo, hHi, hWord⟩ := readOnlyWord_backed roReg.pmaBound rb backed hro
              refine .rvc hfetch decCfg rfl ?_
              refine DataMem.DataExec.bind (DataMem.liftClock (prepare_stride start.cpu pending 2)) ?_
              have hex := DataMem.lw_region_correct hooks roReg start.cpu start.data 2
                (Bare.creg rs1) (Bare.creg rd) (zero_extend (m := 12) (uimm +++ 0b00#2)) hLo hHi hAl
              rw [← hWord]
              dsimp only [executeBase, Load.address]
              rw [Bare.creg_index, Bare.creg_index]
              exact hex

theorem refine_mappedRun {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (codeCfg : Bare.RegionConfig napot pmaBase pmaSize) (cOn : Bare.profile codeCfg = true)
    (handlers : Bare.Handlers) {wBase wSize roBase roSize : BitVec 64}
    {readable writable : Writable}
    (rCov : ReadCover (Bare.toSysConfig codeCfg) readable)
    (wReg : DataMem.DataRegion (Bare.toSysConfig codeCfg) wBase wSize true)
    (wPin : ∀ a : UInt32, writable a = true → wBase.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ wBase.toNat + wSize.toNat)
    (roReg : DataMem.DataRegion (Bare.toSysConfig codeCfg) roBase roSize false)
    (hooks : DataMem.BusHooks) (tail : BitVec 32 → SailM instruction) (cTail : BitVec 16 → SailM instruction)
    {code rom : Fetch} (rb : RomBounds rom writable roBase roSize)
    {start final : RV32Memory.Machine} {count : Nat} (backed : RomBacked rom start.data)
    (ran : RV32Permissions.mappedRun code rom readable writable count start = some final)
    (covered : ∀ k, k < count → ∀ mid,
      RV32Permissions.mappedRun code rom readable writable k start = some mid → CoveredAt napot code mid.cpu.pc)
    (pending : UInt32) :
    Retires codeCfg handlers.fetch (Bare.physical code) hooks tail cTail count
      (⟨start.cpu, pending⟩, start.data) (⟨final.cpu, if count = 0 then pending else final.cpu.pc⟩, final.data) := by
  induction count generalizing start pending with
  | zero => cases Option.some.inj ran; exact .done
  | succ count ih =>
    rw [RV32Permissions.mappedRun] at ran
    cases hstep : RV32Permissions.mappedStep code rom readable writable start with
    | none => rw [hstep] at ran; cases ran
    | some next =>
      rw [hstep] at ran
      have first := refine_mappedStep codeCfg cOn handlers rCov wReg wPin roReg hooks tail cTail
        rb backed (covered 0 (Nat.zero_lt_succ _) start rfl) hstep pending
      have backedNext : RomBacked rom next.data := fun a b hit => by
        have h1 : RV32Permissions.mappedRun code rom readable writable 1 start = some next := by
          rw [RV32Permissions.mappedRun, hstep]; rfl
        exact (RV32Permissions.mappedRun_frame h1 a (rb.roProtect a (by simp [hit])).1).trans (backed a b hit)
      have rest := ih (start := next) backedNext ran (fun k lt mid reached =>
        covered (k + 1) (Nat.succ_lt_succ lt) mid (by rw [RV32Permissions.mappedRun, hstep]; exact reached)) next.cpu.pc
      have last : (if count = 0 then next.cpu.pc else final.cpu.pc) = final.cpu.pc := by
        cases count with | zero => cases Option.some.inj ran; rfl | succ _ => rfl
      rw [last] at rest
      exact .cons first rest

def scanPCsIn (lay : LeanNative.RV32Anf.SymLayout) (cf rf : Fetch) (ok : UInt32 → Bool) :
    Nat → LeanNative.RV32Anf.SymState → Bool
  | 0, _ => true
  | n + 1, s => ok s.pc && match LeanNative.RV32Anf.stepSym lay cf rf s with
    | some s' => scanPCsIn lay cf rf ok n s'
    | none => false

theorem scanPCsIn_covered {napot : BitVec 32}
    {lay : LeanNative.RV32Anf.SymLayout} {fetch rom : Fetch}
    {codeBase romBase : UInt32} {codeBytes romBytes : List UInt8}
    {codeDepth romDepth steps : Nat} {env : Nat → Bool} {sav : Nat → UInt32}
    {r w : Writable} {ok : UInt32 → Bool} {s : LeanNative.RV32Anf.SymState} {m : RV32Memory.Machine}
    (hlay : lay.check = true)
    (hcode : Loaded fetch codeBase codeBytes) (hrom : Loaded rom romBase romBytes)
    (hm : s.Matches lay env sav m)
    (hcov : ∀ pc, ok pc = true → CoveredAt napot fetch pc)
    (hread : ∀ a, lay.writable a = true → r a = true)
    (hwrite : ∀ a, lay.writable a = true → w a = true)
    (hromProt : ∀ a, rom a ≠ none → w a = false)
    (h : scanPCsIn lay
      (LeanNative.RV32Anf.fetchTree codeBase codeDepth (LeanNative.RV32Anf.Tree.ofList codeDepth codeBytes))
      (LeanNative.RV32Anf.fetchTree romBase romDepth (LeanNative.RV32Anf.Tree.ofList romDepth romBytes))
      ok steps s = true) :
    ∀ k, k < steps → ∀ mid, RV32Permissions.mappedRun fetch rom r w k m = some mid →
      CoveredAt napot fetch mid.cpu.pc := by
  have hv := LeanNative.RV32Anf.SymLayout.valid_of_check hlay
  have hcodeExt := LeanNative.RV32Anf.fetchTree_extends_of_loaded hcode codeDepth
  have hromExt := LeanNative.RV32Anf.fetchTree_extends_of_loaded hrom romDepth
  induction steps generalizing s m with
  | zero => intro k lt; exact absurd lt (Nat.not_lt_zero k)
  | succ n ih =>
    intro k lt mid hrun
    simp only [scanPCsIn, Bool.and_eq_true] at h
    obtain ⟨hok, hrest⟩ := h
    cases hstep : LeanNative.RV32Anf.stepSym lay
        (LeanNative.RV32Anf.fetchTree codeBase codeDepth (LeanNative.RV32Anf.Tree.ofList codeDepth codeBytes))
        (LeanNative.RV32Anf.fetchTree romBase romDepth (LeanNative.RV32Anf.Tree.ofList romDepth romBytes)) s with
    | none => rw [hstep] at hrest; cases hrest
    | some s1 =>
      rw [hstep] at hrest
      cases k with
      | zero =>
        cases Option.some.inj hrun
        rw [hm.pcEq]; exact hcov s.pc hok
      | succ k' =>
        obtain ⟨m1, hm1, hmat1⟩ := LeanNative.RV32Anf.stepSym_sound hv hm hstep
        have hm1Ext := RV32Permissions.mappedStep_extends hcodeExt hromExt hm1
        have hm1Run1 : RV32Permissions.mappedRun fetch rom lay.writable lay.writable 1 m = some m1 := by
          rw [RV32Permissions.mappedRun, hm1Ext]; rfl
        have hm1Widen := RV32Permissions.mappedRun_widen hread hwrite hromProt hm1Run1
        rw [RV32Permissions.mappedRun] at hm1Widen hrun
        cases hms : RV32Permissions.mappedStep fetch rom r w m with
        | none => rw [hms] at hrun; cases hrun
        | some m2 =>
          rw [hms] at hm1Widen hrun
          simp only [Option.bind_some, RV32Permissions.mappedRun, Option.some.injEq] at hm1Widen
          subst hm1Widen
          exact ih hmat1 hrest k' (Nat.lt_of_succ_lt_succ lt) mid hrun

end LeanNative.RV32Sail.SignerSail
