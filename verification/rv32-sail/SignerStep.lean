import SignerUnified

set_option autoImplicit false

namespace LeanNative.RV32Sail.SignerSail

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions LeanRV32D.Functions.CtrlMem
open RV32Leaf RV32Scalar RV32Memory RV32Permissions

structure ReadCover (cfg : DataMem.SysConfig) (readable : Writable) : Prop where
  coverByte : ∀ a : UInt32, readable a = true →
    ∃ base size wr, DataMem.DataRegion cfg base size wr ∧
      base.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ base.toNat + size.toNat
  coverWord : ∀ a : UInt32, wordAllowed readable a = true →
    a.toNat % 4 = 0 ∧ ∃ base size wr, DataMem.DataRegion cfg base size wr ∧
      base.toNat ≤ a.toNat ∧ a.toNat + 4 ≤ base.toNat + size.toNat

private theorem word_bounds {pred : Writable} {base size : BitVec 64}
    (fit : base.toNat + size.toNat ≤ 33554432)
    (pin : ∀ a : UInt32, pred a = true → base.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ base.toNat + size.toNat)
    {a : UInt32} (ok : wordAllowed pred a = true) :
    a.toNat % 4 = 0 ∧ base.toNat ≤ a.toNat ∧ a.toNat + 4 ≤ base.toNat + size.toNat := by
  simp only [wordAllowed, Bool.and_eq_true] at ok
  have h0 := pin a ok.1.1.1.2
  have h3 := pin (a + 3) ok.2
  have hnoWrap : (a + 3).toNat = a.toNat + 3 := by
    rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 by rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨Nat.eq_of_beq_eq_true ok.1.1.1.1, h0.1, by omega⟩

theorem readCover_of_region {cfg : DataMem.SysConfig} {base size : BitVec 64} {wr : Bool}
    {readable : Writable} (reg : DataMem.DataRegion cfg base size wr)
    (pin : ∀ a : UInt32, readable a = true → base.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ base.toNat + size.toNat) :
    ReadCover cfg readable :=
  ⟨fun a ok => ⟨base, size, wr, reg, pin a ok⟩,
   fun _ ok => let ⟨al, lo, hi⟩ := word_bounds reg.pmaBound pin ok; ⟨al, base, size, wr, reg, lo, hi⟩⟩

theorem sealed_readCover {readable : Writable}
    (pin : ∀ a : UInt32, readable a = true → 0x2f000 ≤ a.toNat ∧ a.toNat + 1 ≤ 0x61000) :
    ReadCover (Bare.toSysConfig signerSealedConfig) readable := by
  refine ⟨fun a ok => ?_, fun a ok => ?_⟩
  · have ⟨lo, hi⟩ := pin a ok
    by_cases h : a.toNat < 0x60000
    · exact ⟨0x2f000#64, 0x31000#64, true, sealed_rwRegion, lo, by change a.toNat + 1 ≤ 0x60000; omega⟩
    · exact ⟨0x60000#64, 0x1000#64, false, sealed_roSnapshotRegion, by change 0x60000 ≤ a.toNat; omega, hi⟩
  · have ⟨al, lo, hi⟩ := word_bounds (base := 0x2f000#64) (size := 0x32000#64) (by decide) pin ok
    by_cases h : a.toNat < 0x60000
    · exact ⟨al, 0x2f000#64, 0x31000#64, true, sealed_rwRegion, lo, by change a.toNat + 4 ≤ 0x60000; omega⟩
    · exact ⟨al, 0x60000#64, 0x1000#64, false, sealed_roSnapshotRegion, by change 0x60000 ≤ a.toNat; omega, hi⟩

private theorem rvc_exec_eq (h : DataMem.BusHooks) {inst : Inst} {cInst baseInst : instruction}
    (mapped : Bare.MapsRvc inst cInst) (expand : executeCompressed cInst = .ExecuteAs baseInst) :
    executeBase h baseInst = executeDecoded true baseInst := by
  cases mapped <;> cases expand <;> rfl

theorem refine_step {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (codeCfg : Bare.RegionConfig napot pmaBase pmaSize) (cOn : Bare.profile codeCfg = true)
    (handlers : Bare.Handlers) {wBase wSize : BitVec 64}
    {readable writable : Writable}
    (rCov : ReadCover (Bare.toSysConfig codeCfg) readable)
    (wReg : DataMem.DataRegion (Bare.toSysConfig codeCfg) wBase wSize true)
    (wPin : ∀ a : UInt32, writable a = true → wBase.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ wBase.toNat + wSize.toNat)
    (hooks : DataMem.BusHooks) (tail : BitVec 32 → SailM instruction) (cTail : BitVec 16 → SailM instruction)
    {code : Fetch} {start next : RV32Memory.Machine} (covered : CoveredAt napot code start.cpu.pc)
    (ran : RV32Permissions.step code readable writable start = some next) (pending : UInt32) :
    Step codeCfg handlers.fetch (Bare.physical code) hooks tail cTail
      (⟨start.cpu, pending⟩, start.data) (⟨next.cpu, next.cpu.pc⟩, next.data) := by
  rcases covered with baseCov | rvcCov
  · obtain ⟨entry, lo, hi, b0, b1, b2, b3, loaded, tag, sailInst, kind, dec⟩ := baseCov
    have hfetch := Bare.fetchBaseRegion codeCfg cOn handlers loaded tag entry lo hi
    refine .base hfetch (dec _) ?_
    refine DataMem.DataExec.bind (DataMem.liftClock (prepare_stride start.cpu pending 4)) ?_
    rcases kind with ⟨inst, found, mapped⟩ | memKind
    · simp only [RV32Permissions.step, RV32Leaf.step, found, Option.map_some] at ran
      cases Option.some.inj ran
      exact DataMem.liftClock (executeBase_maps hooks mapped start.cpu entry)
    · cases memKind with
      | @lbu src dst imm noReg noSt noStk decL =>
        cases ok : readable (start.cpu.read src + immWord imm) with
        | false => simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, noStk, decL, Load.address, ok, guard] at ran; cases ran
        | true =>
          obtain ⟨rB, rS, wr, rReg, hLo, hHi⟩ := rCov.coverByte _ ok
          simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, noStk, decL, Load.address, ok, guard] at ran
          cases ran
          exact DataMem.lbu_region_correct hooks rReg start.cpu start.data 4 src dst imm hLo hHi
      | @sb rs1 rs2 imm noReg decS =>
        cases ok : writable (start.cpu.read rs1 + immWord imm) with
        | false => simp [RV32Permissions.step, RV32Leaf.step, noReg, decS, Store.address, ok, guard] at ran; cases ran
        | true =>
          have hB := wPin _ ok
          simp [RV32Permissions.step, RV32Leaf.step, noReg, decS, Store.address, ok, guard] at ran
          cases ran
          exact DataMem.sb_region_correct hooks wReg start.cpu start.data 4 rs1 rs2 imm hB.1 hB.2
      | @lw rs1 rd imm noReg noSt noStk noLd decW =>
        cases ok : wordAllowed readable (start.cpu.read rs1 + immWord imm) with
        | false => simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, noStk, noLd, decW, WordOp.address, ok, guard] at ran; cases ran
        | true =>
          obtain ⟨hAl, rB, rS, wr, rReg, hLo, hHi⟩ := rCov.coverWord _ ok
          simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, noStk, noLd, decW, WordOp.address, ok, guard] at ran
          cases ran
          exact DataMem.lw_region_correct hooks rReg start.cpu start.data 4 rs1 rd imm hLo hHi hAl
      | @sw rs1 rs2 imm noReg noSt noStk noLd decW =>
        cases ok : wordAllowed writable (start.cpu.read rs1 + immWord imm) with
        | false => simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, noStk, noLd, decW, WordOp.address, ok, guard] at ran; cases ran
        | true =>
          have ⟨hAl, hLo, hHi⟩ := word_bounds wReg.pmaBound wPin ok
          simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, noStk, noLd, decW, WordOp.address, ok, guard] at ran
          cases ran
          exact DataMem.sw_region_correct hooks wReg start.cpu start.data 4 rs1 rs2 imm hLo hHi hAl
  · obtain ⟨entry, lo, hi, b0, b1, loaded, widePad, tag, cInst, kind, dec⟩ := rvcCov
    have hfetch := Bare.fetchRvc codeCfg cOn handlers loaded widePad tag entry lo hi
    have decCfg : decodeCompressedPrefix (rvcDecodeProfile (Bare.profile codeCfg))
        (cTail (b1.toBitVec ++ b0.toBitVec)) (b1.toBitVec ++ b0.toBitVec) = pure cInst := by
      rw [cOn]; exact dec _
    rcases kind with ⟨inst, found, mapped⟩ | stackKind
    · simp only [RV32Permissions.step, RV32Leaf.step, found, Option.map_some] at ran
      cases Option.some.inj ran
      obtain ⟨baseInst, expand, exec⟩ := Bare.executeRvc mapped start.cpu entry
      refine .rvc hfetch decCfg expand ?_
      refine DataMem.DataExec.bind (DataMem.liftClock (prepare_stride start.cpu pending 2)) ?_
      rw [rvc_exec_eq hooks mapped expand]
      exact DataMem.liftClock (Effects.bind exec (Effects.bind (commitPC _ _) .done))
    · cases stackKind with
      | @lwsp rd uimm noReg noSt decStk =>
        cases ok : wordAllowed readable (start.cpu.read 2 + immWord (zero_extend (m := 12) (uimm +++ 0b00#2))) with
        | false => simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, decStk, StackOp.address, ok, guard] at ran; cases ran
        | true =>
          obtain ⟨hAl, rB, rS, wr, rReg, hLo, hHi⟩ := rCov.coverWord _ ok
          simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, decStk, StackOp.address, ok, guard] at ran
          cases ran
          refine .rvc hfetch decCfg rfl ?_
          refine DataMem.DataExec.bind (DataMem.liftClock (prepare_stride start.cpu pending 2)) ?_
          exact DataMem.lw_region_correct hooks rReg start.cpu start.data 2 2 rd _ hLo hHi hAl
      | @swsp rs2 uimm noReg noSt decStk =>
        cases ok : wordAllowed writable (start.cpu.read 2 + immWord (zero_extend (m := 12) (uimm +++ 0b00#2))) with
        | false => simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, decStk, StackOp.address, ok, guard] at ran; cases ran
        | true =>
          have ⟨hAl, hLo, hHi⟩ := word_bounds wReg.pmaBound wPin ok
          simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, decStk, StackOp.address, ok, guard] at ran
          cases ran
          refine .rvc hfetch decCfg rfl ?_
          refine DataMem.DataExec.bind (DataMem.liftClock (prepare_stride start.cpu pending 2)) ?_
          exact DataMem.sw_region_correct hooks wReg start.cpu start.data 2 2 rs2 _ hLo hHi hAl
      | clw noReg noSt noStk noLd noW _ =>
        simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, noStk, noLd, noW] at ran

theorem refine_run {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (codeCfg : Bare.RegionConfig napot pmaBase pmaSize) (cOn : Bare.profile codeCfg = true)
    (handlers : Bare.Handlers) {wBase wSize : BitVec 64}
    {readable writable : Writable}
    (rCov : ReadCover (Bare.toSysConfig codeCfg) readable)
    (wReg : DataMem.DataRegion (Bare.toSysConfig codeCfg) wBase wSize true)
    (wPin : ∀ a : UInt32, writable a = true → wBase.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ wBase.toNat + wSize.toNat)
    (hooks : DataMem.BusHooks) (tail : BitVec 32 → SailM instruction) (cTail : BitVec 16 → SailM instruction)
    {code : Fetch} {start final : RV32Memory.Machine} {count : Nat}
    (ran : RV32Permissions.run code readable writable count start = some final)
    (covered : ∀ k, k < count → ∀ mid,
      RV32Permissions.run code readable writable k start = some mid → CoveredAt napot code mid.cpu.pc)
    (pending : UInt32) :
    Retires codeCfg handlers.fetch (Bare.physical code) hooks tail cTail count
      (⟨start.cpu, pending⟩, start.data) (⟨final.cpu, if count = 0 then pending else final.cpu.pc⟩, final.data) := by
  induction count generalizing start pending with
  | zero => cases Option.some.inj ran; exact .done
  | succ count ih =>
    rw [RV32Permissions.run] at ran
    cases hstep : RV32Permissions.step code readable writable start with
    | none => rw [hstep] at ran; cases ran
    | some next =>
      rw [hstep] at ran
      have first := refine_step codeCfg cOn handlers rCov wReg wPin hooks tail cTail
        (covered 0 (Nat.zero_lt_succ _) start rfl) hstep pending
      have rest := ih (start := next) ran (fun k lt mid reached =>
        covered (k + 1) (Nat.succ_lt_succ lt) mid (by rw [RV32Permissions.run, hstep]; exact reached)) next.cpu.pc
      have last : (if count = 0 then next.cpu.pc else final.cpu.pc) = final.cpu.pc := by
        cases count with | zero => cases Option.some.inj ran; rfl | succ _ => rfl
      rw [last] at rest
      exact .cons first rest

def pureOpt {α : Type} : SailM α → Option α
  | .pure v => some v
  | .impure .. => none

theorem pureOpt_eq_some {α : Type} {m : SailM α} {v : α} (h : pureOpt m = some v) : m = pure v := by
  cases m with | pure _ => cases Option.some.inj h; rfl | impure _ _ => cases h

private theorem bind_tail {α β : Type} (m : SailM α) (f g : α → SailM β) (v : β)
    (h : (m >>= f) = pure v) (hf : ∀ a, f a = pure v → g a = pure v) : (m >>= g) = pure v := by
  cases m with | pure a => exact hf a h | impure _ _ => cases h

private theorem jp_ite {α β : Type} (c : Bool) (m1 m2 : SailM α) (f g : α → SailM β) (v : β)
    (h : (have jp := f; if c = true then m1 >>= jp else m2 >>= jp) = pure v)
    (hf : ∀ a, f a = pure v → g a = pure v) :
    (have jp := g; if c = true then m1 >>= jp else m2 >>= jp) = pure v := by
  cases c with | false => exact bind_tail m2 f g v h hf | true => exact bind_tail m1 f g v h hf

theorem decodePrefix37_tail (w : BitVec 32) (inst : instruction)
    (h : signerDecode32 (throw Sail.Error.Exit) w = pure inst) :
    ∀ tail, signerDecode32 tail w = pure inst := by
  intro tail; unfold signerDecode32 CtrlMem.decodePrefix37 at h ⊢; revert h
  repeat first
    | (intro h; exact h)
    | (intro h; cases h)
    | (intro h; refine jp_ite _ _ _ _ _ _ h ?_; clear h; intro o; cases o; case some => exact id)
    | (intro h; refine bind_tail _ _ _ _ h ?_; clear h; intro o; first | (cases o; case some => exact id) | skip)

theorem decodeCompressed_tail (half : BitVec 16) (cInst : instruction)
    (h : decodeCompressedPrefix (rvcDecodeProfile true) (throw Sail.Error.Exit) half = pure cInst) :
    ∀ tail, decodeCompressedPrefix (rvcDecodeProfile true) tail half = pure cInst := by
  intro tail; unfold decodeCompressedPrefix at h ⊢; revert h
  repeat first
    | (intro h; exact h)
    | (intro h; cases h)
    | (intro h; refine jp_ite _ _ _ _ _ _ h ?_; clear h; intro o; cases o; case some => exact id)
    | (intro h; refine bind_tail _ _ _ _ h ?_; clear h; intro o; first | (cases o; case some => exact id) | skip)

noncomputable def sailDecode32 (w : BitVec 32) : Option instruction :=
  pureOpt (signerDecode32 (throw Sail.Error.Exit) w)

noncomputable def sailDecode16 (half : BitVec 16) : Option instruction :=
  pureOpt (decodeCompressedPrefix (rvcDecodeProfile true) (throw Sail.Error.Exit) half)

def regOf : regidx → Reg
  | .Regidx b => b.toFin

theorem index_regOf (r : regidx) : index (regOf r) = r := by
  cases r with
  | Regidx b => exact congrArg regidx.Regidx (BitVec.ofFin_toFin b)

end LeanNative.RV32Sail.SignerSail
