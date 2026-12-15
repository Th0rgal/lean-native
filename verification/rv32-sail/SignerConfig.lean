import DataMemory
import Refinement

set_option autoImplicit false

namespace LeanNative.RV32Sail.SignerSail

open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions LeanRV32D.Functions.CtrlMem RV32Memory

local instance : BEq Int := ⟨fun left right => @decide (left = right) (Int.decEq left right)⟩

def Bare.toSysConfig {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (c : Bare.RegionConfig napot pmaBase pmaSize) : DataMem.SysConfig :=
  ⟨c.state.region :: c.state.tail, c.state.protection.cfg, c.state.protection.addresses⟩

theorem toSysConfig_coherent {napot : BitVec 32} {pmaBase pmaSize : BitVec 64}
    (c : Bare.RegionConfig napot pmaBase pmaSize)
    (hStatus : c.status = 0#64) (hIsa : c.isa = 0x4014112d#32) (hSenv : c.senv = 0#64) (hMenv : c.menv = 0#64)
    (hPriv : c.state.protection.privilege = .Machine) (hHart : c.state.protection.split.hart = 0#32) :
    ∀ resp ∈ Bare.regionResponses c, (Bare.toSysConfig c).read resp.1 = some resp.2 := by
  intro resp hmem
  unfold Bare.regionResponses Bare.regionMemoryReads at hmem
  dsimp only at hmem
  rw [hStatus, hIsa, hSenv, hMenv, hPriv, hHart] at hmem
  have hEq : (Privilege.Machine == Privilege.Machine) = true := rfl
  simp only [BareFetch.machineReads, hEq, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
  rcases hmem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

def rwStackArenaWindow : PMA_Region := DataMem.pmaRegion 0x2f000#64 0x31000#64 (DataMem.dataPma true)

def pmpCfgVec (e0 e1 e2 : BitVec 8) : StrictPmp.Config :=
  ((Vector.replicate 64 0#8).set 0 e0).set 1 e1 |>.set 2 e2

def pmpAddrVec (a0 a1 a2 : BitVec 32) : StrictPmp.Addresses :=
  ((Vector.replicate 64 0#32).set 0 a0).set 1 a1 |>.set 2 a2

def signerCaptureConfig : Bare.RegionConfig 0x5fff#32 0x10000#64 0x10000#64 :=
  ⟨{ protection := ⟨⟨pmpCfgVec 0x9d#8 0x9b#8 0#8, pmpAddrVec 0x5fff#32 0xffff#32 0#32, .Machine,
      ⟨0, fun _ _ => (0, .CannotSplit)⟩⟩, .inr rfl, rfl⟩
     attrs := StrictPma.code true, execute := rfl, tail := [DataMem.rwDataWindow] },
    0, 0x4014112d, 0, 0, .inl rfl⟩

def signerSealedConfig : Bare.RegionConfig 0x5fff#32 0x10000#64 0x10000#64 :=
  ⟨{ protection := ⟨⟨pmpCfgVec 0x9d#8 0x99#8 0x9b#8, pmpAddrVec 0x5fff#32 0x181ff#32 0xffff#32, .Machine,
      ⟨0, fun _ _ => (0, .CannotSplit)⟩⟩, .inr rfl, rfl⟩
     attrs := StrictPma.code true, execute := rfl, tail := [rwStackArenaWindow, DataMem.roSnapshotWindow] },
    0, 0x4014112d, 0, 0, .inl rfl⟩

theorem signerCapture_profile : Bare.profile signerCaptureConfig = true := rfl
theorem signerSealed_profile : Bare.profile signerSealedConfig = true := rfl

theorem signerCapture_coherent :
    ∀ resp ∈ Bare.regionResponses signerCaptureConfig, (Bare.toSysConfig signerCaptureConfig).read resp.1 = some resp.2 :=
  toSysConfig_coherent signerCaptureConfig rfl rfl rfl rfl rfl rfl

theorem signerSealed_coherent :
    ∀ resp ∈ Bare.regionResponses signerSealedConfig, (Bare.toSysConfig signerSealedConfig).read resp.1 = some resp.2 :=
  toSysConfig_coherent signerSealedConfig rfl rfl rfl rfl rfl rfl

theorem range_miss {base size : BitVec 64} {attrs : PMA} {tail : List PMA_Region}
    (addr : BitVec 34) (w : Nat) (ok : w = 1 ∨ w = 4)
    (hlim : base.toNat + size.toNat < 2^64)
    (hdisj : base.toNat + size.toNat ≤ addr.toNat ∨ addr.toNat + w ≤ base.toNat) :
    matching_pma_region (DataMem.pmaRegion base size attrs :: tail) (.Physaddr addr) w =
      matching_pma_region tail (.Physaddr addr) w := by
  have bnat : (zero_extend (m := 64) addr).toNat = addr.toNat := BitVec.toNat_setWidth_of_le (b := addr) (w' := 64) (by decide)
  have wnat : (to_bits (l := 64) w).toNat = w := by rcases ok with rfl | rfl <;> rfl
  have hlt : addr.toNat + w < 2^64 := by have := addr.isLt; rcases ok with rfl | rfl <;> omega
  have sum : (zero_extend (m := 64) addr + to_bits (l := 64) w).toNat = addr.toNat + w := by
    rw [BitVec.toNat_add_of_lt (by rw [bnat, wnat]; omega), bnat, wnat]
  have hr : (base + size - base).toNat = size.toNat := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have hmiss : range_subset (zero_extend (m := 64) addr) (to_bits (l := 64) w) base size = false := by
    unfold range_subset zopz0zIzJ_u; dsimp only
    rcases hdisj with hge | hle
    · have s2 : (zero_extend (m := 64) addr + to_bits (l := 64) w - base).toNat = addr.toNat + w - base.toNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [sum]; omega)), sum]
      have hbad : (BitVec.toNatInt (zero_extend (m := 64) addr + to_bits (l := 64) w - base) ≤b BitVec.toNatInt (base + size - base)) = false := by
        change decide (((zero_extend (m := 64) addr + to_bits (l := 64) w - base).toNat : Int) ≤ ((base + size - base).toNat : Int)) = false
        rw [s2, hr]; exact decide_eq_false (by rcases ok with rfl | rfl <;> omega)
      rw [hbad, Bool.false_and, Bool.and_false]
    · have s1 : (zero_extend (m := 64) addr - base).toNat = 2^64 - (base.toNat - addr.toNat) := by
        rw [BitVec.toNat_sub, bnat]; rcases ok with rfl | rfl <;> omega
      have hbad : (BitVec.toNatInt (zero_extend (m := 64) addr - base) ≤b BitVec.toNatInt (base + size - base)) = false := by
        change decide (((zero_extend (m := 64) addr - base).toNat : Int) ≤ ((base + size - base).toNat : Int)) = false
        rw [s1, hr]; exact decide_eq_false (by rcases ok with rfl | rfl <;> omega)
      rw [hbad, Bool.false_and]
  simp only [matching_pma_region, matching_pma_region_bits_range, bits_of_physaddr, DataMem.pmaRegion, hmiss, Bool.false_eq_true, ↓reduceIte]

private theorem pmp_nomatch {start limit : Nat} (addr width : Nat) (_pos : 0 < width)
    (hdisj : limit ≤ addr ∨ addr + width ≤ start) :
    pmpRangeMatch start limit addr width = .PMP_NoMatch := by
  have cast : (addr : Int) + width = ((addr + width : Nat) : Int) := rfl
  rcases hdisj with hge | hle
  · have h : (limit ≤b addr) = true := decide_eq_true hge
    unfold pmpRangeMatch; rw [h, Bool.or_true]; rfl
  · have h : ((addr : Int) + width ≤b start) = true := by rw [cast]; exact decide_eq_true (Int.ofNat_le.mpr hle)
    unfold pmpRangeMatch; rw [h, Bool.true_or]; rfl

private theorem pmp_hit0 (cfg : DataMem.SysConfig) (access : CtrlMem.Access) (addr : BitVec 34) (w : Nat)
    (ok : w = 1 ∨ w = 4) (h0 : cfg.pmpcfg[0]! = 0x9d#8) (ha0 : cfg.pmpaddr[0]! = 0x5fff#32)
    (lo : 0x10000 ≤ addr.toNat) (hi : addr.toNat + w ≤ 0x20000) :
    (access = .Load .Data → DataMem.SysOnly cfg (StrictPmp.pmpCheck (.Physaddr addr) w access .Machine) none) ∧
    (access = .Store .Data → DataMem.SysOnly cfg (StrictPmp.pmpCheck (.Physaddr addr) w access .Machine) (some (.E_SAMO_Access_Fault ()))) := by
  have hm : pmpRangeMatch 0x10000 0x20000 addr.toNat (to_bits (l := 32) w).toNat = .PMP_Match := by
    rcases ok with rfl | rfl <;> exact StrictPmp.region _ _ lo hi (by decide)
  have hrun : ∀ res, ((access = .Load .Data ∧ res = none) ∨ (access = .Store .Data ∧ res = some (.E_SAMO_Access_Fault ()))) →
      DataMem.SysOnly cfg (StrictPmp.pmpCheck (.Physaddr addr) w access .Machine) res := by
    intro res hcase
    have fin : StrictPmp.FirstEntry cfg.pmpcfg cfg.pmpaddr res (StrictPmp.pmpCheck (.Physaddr addr) w access .Machine) := by
      simp only [StrictPmp.pmpCheck, forIn, forIn', IntRange.forIn']; rw [IntRange.forIn'.loop, dite_eq_left (by decide)]
      apply StrictPmp.ReadThen.step; apply StrictPmp.ReadThen.step; apply StrictPmp.ReadThen.step
      simp only [Int.toNat_zero, FreeM.bind, pure, bind]
      have hi0 : cfg.pmpcfg[(0 : Int)]! = 0x9d#8 := h0
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [hi0, h0, ha0]; (conv => lhs; arg 1; arg 1; arg 1; whnf); erw [hm]; rfl)
    obtain ⟨_, h1, m1⟩ := StrictPmp.ReadThen.expose fin; obtain ⟨_, h2, m2⟩ := StrictPmp.ReadThen.expose m1; obtain ⟨_, h3, m3⟩ := StrictPmp.ReadThen.expose m2
    rw [h1]; apply DataMem.SysOnly.readSys (r := .pmpcfg_n) rfl (DataMem.sep_cfg (.inr (.inl rfl)))
    rw [h2]; apply DataMem.SysOnly.readSys (r := .pmpcfg_n) rfl (DataMem.sep_cfg (.inr (.inl rfl)))
    rw [h3]; apply DataMem.SysOnly.readSys (r := .pmpaddr_n) rfl (DataMem.sep_cfg (.inr (.inr rfl))); rw [m3]; exact .done
  exact ⟨fun h => hrun none (.inl ⟨h, rfl⟩), fun h => hrun _ (.inr ⟨h, rfl⟩)⟩

private inductive PmpReads (cfg : StrictPmp.Config) (addrs : StrictPmp.Addresses) (res : Option ExceptionType) : StrictPmp.Check → Prop where
  | done : PmpReads cfg addrs res (FreeM.pure res)
  | cfgStep {next} (rest : PmpReads cfg addrs res (next cfg)) :
      PmpReads cfg addrs res (.impure (.inl (.ok (.regRead .pmpcfg_n none))) next)
  | addrStep {next} (rest : PmpReads cfg addrs res (next addrs)) :
      PmpReads cfg addrs res (.impure (.inl (.ok (.regRead .pmpaddr_n none))) next)

private theorem PmpReads.toSys {cfg : DataMem.SysConfig} {res : Option ExceptionType} {m : StrictPmp.Check}
    (h : PmpReads cfg.pmpcfg cfg.pmpaddr res m) : DataMem.SysOnly cfg m res := by
  induction h with
  | done => exact .done
  | cfgStep _ ih => exact DataMem.SysOnly.readSys (r := .pmpcfg_n) rfl (DataMem.sep_cfg (.inr (.inl rfl))) ih
  | addrStep _ ih => exact DataMem.SysOnly.readSys (r := .pmpaddr_n) rfl (DataMem.sep_cfg (.inr (.inr rfl))) ih

private abbrev pmpRange : IntRange := { stop := sys_pmp_count - 1, step_pos := by decide }

private theorem pmp_reads_loop2 {cfg : StrictPmp.Config} {addrs : StrictPmp.Addresses} {res : Option ExceptionType}
    {f : (i : Int) → i ∈ pmpRange → Unit → SailME (Option ExceptionType) (ForInStep Unit)}
    {hs0 : (0 - pmpRange.start) % pmpRange.step = 0}
    {tail : Unit → SailME (Option ExceptionType) (Option ExceptionType)}
    (h : ∀ k : Unit → SailME (Option ExceptionType) Unit,
      PmpReads cfg addrs res (PreSail.PreSailME.run ((f 0 (by decide) () >>= fun s0 => match s0 with
        | .done b => pure b
        | .yield b0 => f 1 (by decide) b0 >>= fun s1 => match s1 with
          | .done b1 => pure b1
          | .yield b1 => k b1) >>= tail))) :
    PmpReads cfg addrs res (PreSail.PreSailME.run (IntRange.forIn'.loop pmpRange f () 0 hs0 >>= tail)) := by
  have hk : IntRange.forIn'.loop pmpRange f () 0 hs0 =
      (f 0 (by decide) () >>= fun s0 => match s0 with
        | .done b => pure b
        | .yield b0 => f 1 (by decide) b0 >>= fun s1 => match s1 with
          | .done b1 => pure b1
          | .yield b1 => IntRange.forIn'.loop pmpRange f b1 (1 + pmpRange.step) (by decide)) := by
    rw [IntRange.forIn'.loop, dite_eq_left (by decide)]
    congr 1; funext s0; cases s0
    · rfl
    · dsimp only; rw [IntRange.forIn'.loop, dite_eq_left (by decide)]
      congr 1; funext s1; cases s1 <;> rfl
  rw [hk]; exact h _

private theorem pmp_reads_loop3 {cfg : StrictPmp.Config} {addrs : StrictPmp.Addresses} {res : Option ExceptionType}
    {f : (i : Int) → i ∈ pmpRange → Unit → SailME (Option ExceptionType) (ForInStep Unit)}
    {hs0 : (0 - pmpRange.start) % pmpRange.step = 0}
    {tail : Unit → SailME (Option ExceptionType) (Option ExceptionType)}
    (h : ∀ k : Unit → SailME (Option ExceptionType) Unit,
      PmpReads cfg addrs res (PreSail.PreSailME.run ((f 0 (by decide) () >>= fun s0 => match s0 with
        | .done b => pure b
        | .yield b0 => f 1 (by decide) b0 >>= fun s1 => match s1 with
          | .done b1 => pure b1
          | .yield b1 => f 2 (by decide) b1 >>= fun s2 => match s2 with
            | .done b2 => pure b2
            | .yield b2 => k b2) >>= tail))) :
    PmpReads cfg addrs res (PreSail.PreSailME.run (IntRange.forIn'.loop pmpRange f () 0 hs0 >>= tail)) := by
  have hk : IntRange.forIn'.loop pmpRange f () 0 hs0 =
      (f 0 (by decide) () >>= fun s0 => match s0 with
        | .done b => pure b
        | .yield b0 => f 1 (by decide) b0 >>= fun s1 => match s1 with
          | .done b1 => pure b1
          | .yield b1 => f 2 (by decide) b1 >>= fun s2 => match s2 with
            | .done b2 => pure b2
            | .yield b2 => IntRange.forIn'.loop pmpRange f b2 (2 + pmpRange.step) (by decide)) := by
    rw [IntRange.forIn'.loop, dite_eq_left (by decide)]
    congr 1; funext s0; cases s0
    · rfl
    · dsimp only; rw [IntRange.forIn'.loop, dite_eq_left (by decide)]
      congr 1; funext s1; cases s1
      · rfl
      · dsimp only; rw [IntRange.forIn'.loop, dite_eq_left (by decide)]
        congr 1; funext s2; cases s2 <;> rfl
  rw [hk]; exact h _

private theorem pmp_check_entry1 (cfg : DataMem.SysConfig) (access : CtrlMem.Access) (addr : BitVec 34) (w : Nat)
    (ok : w = 1 ∨ w = 4) (h0 : cfg.pmpcfg[0]! = 0x9d#8) (ha0 : cfg.pmpaddr[0]! = 0x5fff#32)
    (hdisj0 : 0x20000 ≤ addr.toNat ∨ addr.toNat + w ≤ 0x10000)
    (e1 : BitVec 8) (a1 : BitVec 32) (h1 : cfg.pmpcfg[1]! = e1) (ha1 : cfg.pmpaddr[1]! = a1)
    (lo1 : StrictPmp.lower a1 ≤ addr.toNat) (hi1 : addr.toNat + w ≤ StrictPmp.upper a1) (res : Option ExceptionType)
    (hc : (e1 = 0x9b#8 ∧ (access = .Load .Data ∨ access = .Store .Data) ∧ res = none) ∨
      (e1 = 0x99#8 ∧ access = .Load .Data ∧ res = none) ∨
      (e1 = 0x99#8 ∧ access = .Store .Data ∧ res = some (.E_SAMO_Access_Fault ()))) :
    DataMem.SysOnly cfg (StrictPmp.pmpCheck (.Physaddr addr) w access .Machine) res := by
  have hm0 : pmpRangeMatch 0x10000 0x20000 addr.toNat (to_bits (l := 32) w).toNat = .PMP_NoMatch := by
    rcases ok with rfl | rfl <;> exact pmp_nomatch _ _ (by decide) hdisj0
  have hm1 : pmpRangeMatch (StrictPmp.lower a1) (StrictPmp.upper a1) addr.toNat (to_bits (l := 32) w).toNat = .PMP_Match := by
    rcases ok with rfl | rfl <;> exact StrictPmp.region _ _ lo1 hi1 (by decide)
  have hi0 : cfg.pmpcfg[(0 : Int)]! = 0x9d#8 := h0
  have hi1 : cfg.pmpcfg[(1 : Int)]! = e1 := h1
  apply PmpReads.toSys
  simp only [StrictPmp.pmpCheck, show (sys_pmp_count == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, forIn, forIn', IntRange.forIn']
  apply pmp_reads_loop2; intro k
  apply PmpReads.cfgStep; apply PmpReads.cfgStep; apply PmpReads.addrStep
  simp only [Int.toNat_zero, FreeM.bind, pure, bind, hi0, h0, ha0]
  (conv => arg 4; arg 1; arg 1; arg 1; whnf); erw [hm0]
  simp only [show ((1 : Int) >b 0) = true from rfl, ↓reduceIte,
    show ((1 - 1 : Int).toNat) = 0 from rfl, show ((1 : Int).toNat) = 1 from rfl, FreeM.bind]
  apply PmpReads.cfgStep; apply PmpReads.addrStep
  simp only [FreeM.bind, pure, bind, h0, ha0]
  apply PmpReads.cfgStep; apply PmpReads.cfgStep; apply PmpReads.addrStep
  rcases hc with ⟨rfl, hacc, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hacc with rfl | rfl <;> (
      simp only [FreeM.bind, pure, bind, hi1, h1, ha1]
      (conv => arg 4; arg 1; arg 1; arg 1; whnf); erw [hm1]; exact .done)
  · simp only [FreeM.bind, pure, bind, hi1, h1, ha1]
    (conv => arg 4; arg 1; arg 1; arg 1; whnf); erw [hm1]; exact .done
  · simp only [FreeM.bind, pure, bind, hi1, h1, ha1]
    (conv => arg 4; arg 1; arg 1; arg 1; whnf); erw [hm1]; exact .done

private theorem pmp_check_entry2 (cfg : DataMem.SysConfig) (access : CtrlMem.Access) (addr : BitVec 34) (w : Nat)
    (ok : w = 1 ∨ w = 4) (h0 : cfg.pmpcfg[0]! = 0x9d#8) (ha0 : cfg.pmpaddr[0]! = 0x5fff#32)
    (hdisj0 : 0x20000 ≤ addr.toNat ∨ addr.toNat + w ≤ 0x10000)
    (h1 : cfg.pmpcfg[1]! = 0x99#8) (ha1 : cfg.pmpaddr[1]! = 0x181ff#32)
    (hdisj1 : 0x61000 ≤ addr.toNat ∨ addr.toNat + w ≤ 0x60000)
    (h2 : cfg.pmpcfg[2]! = 0x9b#8) (ha2 : cfg.pmpaddr[2]! = 0xffff#32)
    (hi2 : addr.toNat + w ≤ 0x80000) (hacc : access = .Load .Data ∨ access = .Store .Data) :
    DataMem.SysOnly cfg (StrictPmp.pmpCheck (.Physaddr addr) w access .Machine) none := by
  have hm0 : pmpRangeMatch 0x10000 0x20000 addr.toNat (to_bits (l := 32) w).toNat = .PMP_NoMatch := by
    rcases ok with rfl | rfl <;> exact pmp_nomatch _ _ (by decide) hdisj0
  have hm1 : pmpRangeMatch 0x60000 0x61000 addr.toNat (to_bits (l := 32) w).toNat = .PMP_NoMatch := by
    rcases ok with rfl | rfl <;> exact pmp_nomatch _ _ (by decide) hdisj1
  have hm2 : pmpRangeMatch 0 0x80000 addr.toNat (to_bits (l := 32) w).toNat = .PMP_Match := by
    rcases ok with rfl | rfl <;> exact StrictPmp.region _ _ (Nat.zero_le _) hi2 (by decide)
  have hi0 : cfg.pmpcfg[(0 : Int)]! = 0x9d#8 := h0
  have h1i : cfg.pmpcfg[(1 : Int)]! = 0x99#8 := h1
  have h2i : cfg.pmpcfg[(2 : Int)]! = 0x9b#8 := h2
  apply PmpReads.toSys
  simp only [StrictPmp.pmpCheck, show (sys_pmp_count == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, forIn, forIn', IntRange.forIn']
  apply pmp_reads_loop3; intro k
  apply PmpReads.cfgStep; apply PmpReads.cfgStep; apply PmpReads.addrStep
  simp only [Int.toNat_zero, FreeM.bind, pure, bind, hi0, h0, ha0]
  (conv => arg 4; arg 1; arg 1; arg 1; whnf); erw [hm0]
  simp only [show ((1 : Int) >b 0) = true from rfl, ↓reduceIte,
    show ((1 - 1 : Int).toNat) = 0 from rfl, show ((1 : Int).toNat) = 1 from rfl, FreeM.bind]
  apply PmpReads.cfgStep; apply PmpReads.addrStep
  simp only [FreeM.bind, pure, bind, h0, ha0]
  apply PmpReads.cfgStep; apply PmpReads.cfgStep; apply PmpReads.addrStep
  simp only [FreeM.bind, pure, bind, h1i, h1, ha1]
  (conv => arg 4; arg 1; arg 1; arg 1; whnf); erw [hm1]
  simp only [show ((2 : Int) >b 0) = true from rfl, ↓reduceIte,
    show ((2 - 1 : Int).toNat) = 1 from rfl, show ((2 : Int).toNat) = 2 from rfl, FreeM.bind]
  apply PmpReads.cfgStep; apply PmpReads.addrStep
  simp only [FreeM.bind, pure, bind, h1, ha1]
  apply PmpReads.cfgStep; apply PmpReads.cfgStep; apply PmpReads.addrStep
  rcases hacc with rfl | rfl <;> (
    simp only [FreeM.bind, pure, bind, h2i, h2, ha2]
    (conv => arg 4; arg 1; arg 1; arg 1; whnf); erw [hm2]; exact .done)

theorem capture_dataRegion : DataMem.DataRegion (Bare.toSysConfig signerCaptureConfig) 0x2f000#64 0x41000#64 true := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
  · intro addr w ok lo hi
    have hmiss := range_miss (base := 0x10000#64) (size := 0x10000#64) (attrs := StrictPma.code true) (tail := [DataMem.rwDataWindow]) addr w ok (by decide) (.inl (by change 0x2f000 ≤ addr.toNat at lo; change 0x10000 + 0x10000 ≤ addr.toNat; omega))
    have hhit := DataMem.range_hit 0x2f000#64 0x41000#64 (DataMem.dataPma true) [] addr w ok (by decide) lo hi
    exact ⟨0x2f000#64, 0x41000#64, DataMem.dataPma true, hmiss.trans hhit, rfl, rfl, fun _ => rfl⟩
  · intro addr w ok lo hi
    exact pmp_check_entry1 (Bare.toSysConfig signerCaptureConfig) (.Load .Data) addr w ok rfl rfl (.inl (by change 0x2f000 ≤ addr.toNat at lo; omega)) 0x9b#8 0xffff#32 rfl rfl (Nat.zero_le _) (by change addr.toNat + w ≤ 0x70000 at hi; exact Nat.le_trans hi (by decide)) none (.inl ⟨rfl, .inl rfl, rfl⟩)
  · intro _ addr w ok lo hi
    exact pmp_check_entry1 (Bare.toSysConfig signerCaptureConfig) (.Store .Data) addr w ok rfl rfl (.inl (by change 0x2f000 ≤ addr.toNat at lo; omega)) 0x9b#8 0xffff#32 rfl rfl (Nat.zero_le _) (by change addr.toNat + w ≤ 0x70000 at hi; exact Nat.le_trans hi (by decide)) none (.inl ⟨rfl, .inr rfl, rfl⟩)

theorem capture_rodataRegion : DataMem.DataRegion (Bare.toSysConfig signerCaptureConfig) 0x10000#64 0x10000#64 false := by
  refine ⟨by decide +kernel, ?_, ?_, fun h => nomatch h⟩
  · intro addr w ok lo hi
    exact ⟨0x10000#64, 0x10000#64, StrictPma.code true, DataMem.range_hit 0x10000#64 0x10000#64 (StrictPma.code true) [DataMem.rwDataWindow] addr w ok (by decide) lo hi, rfl, rfl, fun h => nomatch h⟩
  · intro addr w ok lo hi
    exact (pmp_hit0 (Bare.toSysConfig signerCaptureConfig) (.Load .Data) addr w ok rfl rfl lo hi).1 rfl

theorem sealed_rwRegion : DataMem.DataRegion (Bare.toSysConfig signerSealedConfig) 0x2f000#64 0x31000#64 true := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
  · intro addr w ok lo hi
    have hmiss := range_miss (base := 0x10000#64) (size := 0x10000#64) (attrs := StrictPma.code true) (tail := [rwStackArenaWindow, DataMem.roSnapshotWindow]) addr w ok (by decide) (.inl (by change 0x2f000 ≤ addr.toNat at lo; change 0x10000 + 0x10000 ≤ addr.toNat; omega))
    have hhit := DataMem.range_hit 0x2f000#64 0x31000#64 (DataMem.dataPma true) [DataMem.roSnapshotWindow] addr w ok (by decide) lo hi
    exact ⟨0x2f000#64, 0x31000#64, DataMem.dataPma true, hmiss.trans hhit, rfl, rfl, fun _ => rfl⟩
  · intro addr w ok lo hi
    exact pmp_check_entry2 (Bare.toSysConfig signerSealedConfig) (.Load .Data) addr w ok rfl rfl (.inl (by change 0x2f000 ≤ addr.toNat at lo; omega)) rfl rfl (.inr (by change addr.toNat + w ≤ 0x60000 at hi; exact hi)) rfl rfl (by change addr.toNat + w ≤ 0x60000 at hi; omega) (.inl rfl)
  · intro _ addr w ok lo hi
    exact pmp_check_entry2 (Bare.toSysConfig signerSealedConfig) (.Store .Data) addr w ok rfl rfl (.inl (by change 0x2f000 ≤ addr.toNat at lo; omega)) rfl rfl (.inr (by change addr.toNat + w ≤ 0x60000 at hi; exact hi)) rfl rfl (by change addr.toNat + w ≤ 0x60000 at hi; omega) (.inr rfl)

theorem sealed_roSnapshotRegion : DataMem.DataRegion (Bare.toSysConfig signerSealedConfig) 0x60000#64 0x1000#64 false := by
  refine ⟨by decide +kernel, ?_, ?_, fun h => nomatch h⟩
  · intro addr w ok lo hi
    have hmiss0 := range_miss (base := 0x10000#64) (size := 0x10000#64) (attrs := StrictPma.code true) (tail := [rwStackArenaWindow, DataMem.roSnapshotWindow]) addr w ok (by decide) (.inl (by change 0x60000 ≤ addr.toNat at lo; change 0x10000 + 0x10000 ≤ addr.toNat; omega))
    have hmiss1 := range_miss (base := 0x2f000#64) (size := 0x31000#64) (attrs := DataMem.dataPma true) (tail := [DataMem.roSnapshotWindow]) addr w ok (by decide) (.inl (by change 0x60000 ≤ addr.toNat at lo; change 0x2f000 + 0x31000 ≤ addr.toNat; omega))
    have hhit := DataMem.range_hit 0x60000#64 0x1000#64 (DataMem.dataPma false) [] addr w ok (by decide) lo hi
    exact ⟨0x60000#64, 0x1000#64, DataMem.dataPma false, hmiss0.trans (hmiss1.trans hhit), rfl, rfl, fun h => nomatch h⟩
  · intro addr w ok lo hi
    exact pmp_check_entry1 (Bare.toSysConfig signerSealedConfig) (.Load .Data) addr w ok rfl rfl (.inl (by change 0x60000 ≤ addr.toNat at lo; omega)) 0x99#8 0x181ff#32 rfl rfl lo hi none (.inr (.inl ⟨rfl, rfl, rfl⟩))

theorem sealed_rodataRegion : DataMem.DataRegion (Bare.toSysConfig signerSealedConfig) 0x10000#64 0x10000#64 false := by
  refine ⟨by decide +kernel, ?_, ?_, fun h => nomatch h⟩
  · intro addr w ok lo hi
    exact ⟨0x10000#64, 0x10000#64, StrictPma.code true, DataMem.range_hit 0x10000#64 0x10000#64 (StrictPma.code true) [rwStackArenaWindow, DataMem.roSnapshotWindow] addr w ok (by decide) lo hi, rfl, rfl, fun h => nomatch h⟩
  · intro addr w ok lo hi
    exact (pmp_hit0 (Bare.toSysConfig signerSealedConfig) (.Load .Data) addr w ok rfl rfl lo hi).1 rfl

theorem store_denied_rx_on_capture (addr : BitVec 34) (w : Nat) (ok : w = 1 ∨ w = 4)
    (inLo : 0x10000 ≤ addr.toNat) (inHi : addr.toNat + w ≤ 0x20000) (st : RV32Sail.Machine × Bytes) :
    DataMem.WriteFault (Bare.toSysConfig signerCaptureConfig) addr w (.E_SAMO_Access_Fault ()) st :=
  DataMem.store_denied_hit addr w (DataMem.range_hit 0x10000#64 0x10000#64 (StrictPma.code true) [DataMem.rwDataWindow] addr w ok (by decide) inLo inHi) rfl
    (some (.E_SAMO_Access_Fault ())) ((pmp_hit0 (Bare.toSysConfig signerCaptureConfig) (.Store .Data) addr w ok rfl rfl inLo inHi).2 rfl) (.inr rfl) st

theorem store_denied_rx_on_sealed (addr : BitVec 34) (w : Nat) (ok : w = 1 ∨ w = 4)
    (inLo : 0x10000 ≤ addr.toNat) (inHi : addr.toNat + w ≤ 0x20000) (st : RV32Sail.Machine × Bytes) :
    DataMem.WriteFault (Bare.toSysConfig signerSealedConfig) addr w (.E_SAMO_Access_Fault ()) st :=
  DataMem.store_denied_hit addr w (DataMem.range_hit 0x10000#64 0x10000#64 (StrictPma.code true) [rwStackArenaWindow, DataMem.roSnapshotWindow] addr w ok (by decide) inLo inHi) rfl
    (some (.E_SAMO_Access_Fault ())) ((pmp_hit0 (Bare.toSysConfig signerSealedConfig) (.Store .Data) addr w ok rfl rfl inLo inHi).2 rfl) (.inr rfl) st

theorem store_denied_snapshot_on_sealed (addr : BitVec 34) (w : Nat) (ok : w = 1 ∨ w = 4)
    (inLo : 0x60000 ≤ addr.toNat) (inHi : addr.toNat + w ≤ 0x61000) (st : RV32Sail.Machine × Bytes) :
    DataMem.WriteFault (Bare.toSysConfig signerSealedConfig) addr w (.E_SAMO_Access_Fault ()) st := by
  have hmiss0 := range_miss (base := 0x10000#64) (size := 0x10000#64) (attrs := StrictPma.code true) (tail := [rwStackArenaWindow, DataMem.roSnapshotWindow]) addr w ok (by decide) (.inl (by change 0x10000 + 0x10000 ≤ addr.toNat; omega))
  have hmiss1 := range_miss (base := 0x2f000#64) (size := 0x31000#64) (attrs := DataMem.dataPma true) (tail := [DataMem.roSnapshotWindow]) addr w ok (by decide) (.inl (by change 0x2f000 + 0x31000 ≤ addr.toNat; omega))
  have hhit := DataMem.range_hit 0x60000#64 0x1000#64 (DataMem.dataPma false) [] addr w ok (by decide) inLo inHi
  exact DataMem.store_denied_hit addr w (hmiss0.trans (hmiss1.trans hhit)) rfl (some (.E_SAMO_Access_Fault ()))
    (pmp_check_entry1 (Bare.toSysConfig signerSealedConfig) (.Store .Data) addr w ok rfl rfl (.inl (by omega)) 0x99#8 0x181ff#32 rfl rfl inLo inHi (some (.E_SAMO_Access_Fault ())) (.inr (.inr ⟨rfl, rfl, rfl⟩))) (.inr rfl) st

end LeanNative.RV32Sail.SignerSail
