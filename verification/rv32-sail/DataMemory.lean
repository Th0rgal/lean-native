import ControlFlow
import BareRead
import MemoryRead
import LeanNative.Semantics.RV32Permissions
set_option autoImplicit false
namespace LeanNative.RV32Sail.DataMem
open Sail Sail.ArchSem LeanRV32D LeanRV32D.Functions LeanRV32D.Functions.CtrlMem RV32Leaf RV32Memory RV32Permissions
structure SysConfig where
  pma : List PMA_Region
  pmpcfg : Functions.StrictPmp.Config
  pmpaddr : Functions.StrictPmp.Addresses
def SysConfig.read (cfg : SysConfig) : (r : Register) → Option (RegisterType r)
  | .mstatus => some 0#64 | .cur_privilege => some .Machine | .misa => some 0x4014112d#32 | .senvcfg => some 0#64 | .menvcfg => some 0#64
  | .pma_regions => some cfg.pma | .pmpcfg_n => some cfg.pmpcfg | .pmpaddr_n => some cfg.pmpaddr | .mhartid => some 0#32 | .htif_tohost_base => some none | _ => none
def busReadBytes (data : Bytes) (addr : BitVec 34) : (w : Nat) → BitVec (8 * w)
  | 1 => (data (UInt32.ofBitVec (addr.setWidth 32))).toBitVec | 4 => (RV32Word.load data (UInt32.ofBitVec (addr.setWidth 32))).toBitVec | _ => 0
def busWriteBytes (data : Bytes) (addr : BitVec 34) : (w : Nat) → BitVec (8 * w) → Bytes
  | 1, val => put data (UInt32.ofBitVec (addr.setWidth 32)) (UInt8.ofBitVec val) | 4, val => RV32Word.store data (UInt32.ofBitVec (addr.setWidth 32)) (UInt32.ofBitVec val) | _, _ => data
inductive DataExec (cfg : SysConfig) {α : Type} : SailM α → RV32Sail.Machine × Bytes → α → RV32Sail.Machine × Bytes → Prop where
  | done {st val} : DataExec cfg (pure val) st val st
  | readReg {st fin res} (c : Cell) (s : Port) (m : c.port = some s) (k : RegisterType s.name → SailM α) (r : DataExec cfg (k (cast s.word.symm (st.1.read c).toBitVec)) st res fin) : DataExec cfg (.impure (.inl (.ok (.regRead s.name none))) k) st res fin
  | writeReg {st fin res} (c : Cell) (s : Port) (m : c.port = some s) (v : BitVec 32) (k : PUnit → SailM α) (r : DataExec cfg (k ⟨⟩) (st.1.write (UInt32.ofBitVec v) c, st.2) res fin) : DataExec cfg (.impure (.inl (.ok (.regWrite s.name none (cast s.word.symm v)))) k) st res fin
  | readSys {st fin res} (r : Register) (v : RegisterType r) (h : cfg.read r = some v) (k : RegisterType r → SailM α) (rest : DataExec cfg (k v) st res fin) : DataExec cfg (.impure (.inl (.ok (.regRead r none))) k) st res fin
  | memRead {st fin res} (req : MemRequest) (ok : req.size = 1 ∨ req.size = 4) (kd : req.accessKind = .AK_Read (.Read_plain, .Load .Data)) (nt : req.numTag = 0) (k : Except Unit (BitVec (8 * req.size) × BitVec req.numTag) → SailM α) (rest : DataExec cfg (k (.ok (busReadBytes st.2 req.address req.size, 0))) st res fin) : DataExec cfg (.impure (.inl (.ok (.memRead req))) k) st res fin
  | memAnnounce {st fin res} (req : MemRequest) (kd : req.accessKind = .AK_Write (.Write_plain, .Store .Data)) (k : Unit → SailM α) (rest : DataExec cfg (k ()) st res fin) : DataExec cfg (.impure (.inl (.ok (.memWriteAnnounce req))) k) st res fin
  | memWrite {st fin res} (req : MemRequest) (v : BitVec (8 * req.size)) (t : BitVec req.numTag) (ok : req.size = 1 ∨ req.size = 4) (kd : req.accessKind = .AK_Write (.Write_plain, .Store .Data)) (nt : req.numTag = 0) (k : Except Unit Unit → SailM α) (rest : DataExec cfg (k (.ok ())) (st.1, busWriteBytes st.2 req.address req.size v) res fin) : DataExec cfg (.impure (.inl (.ok (.memWrite req v t))) k) st res fin
inductive SysOnly (cfg : SysConfig) {α : Type} : SailM α → α → Prop where
  | done {v} : SysOnly cfg (pure v) v
  | readSys {r v res} (h : cfg.read r = some v) (sep : ∀ c : Cell, c.port.map Port.name ≠ some r) {k : RegisterType r → SailM α} (rest : SysOnly cfg (k v) res) : SysOnly cfg (.impure (.inl (.ok (.regRead r none))) k) res
section
variable {cfg : SysConfig} {base size : BitVec 64} {attrs : PMA}
theorem DataExec.bind {α β : Type} {st mid fin : RV32Sail.Machine × Bytes} {val : α} {res : β} {act : SailM α} {cont : α → SailM β} (h1 : DataExec cfg act st val mid) (h2 : DataExec cfg (cont val) mid res fin) : DataExec cfg (act >>= cont) st res fin := by
  induction h1 with
  | done => exact h2 | readReg c s m _ _ ih => exact .readReg c s m _ (ih h2) | writeReg c s m v _ _ ih => exact .writeReg c s m v _ (ih h2)
  | readSys r v h _ _ ih => exact .readSys r v h _ (ih h2) | memRead req ok k nt _ _ ih => exact .memRead req ok k nt _ (ih h2)
  | memAnnounce req k _ _ ih => exact .memAnnounce req k _ (ih h2) | memWrite req v t ok k nt _ _ ih => exact .memWrite req v t ok k nt _ (ih h2)
theorem liftClock {α : Type} {m1 m2 : RV32Sail.Machine} {data : Bytes} {val : α} {act : SailM α} (h : ClockRuns act m1 val m2) : DataExec cfg act (m1, data) val (m2, data) := by
  induction h with | done => exact .done | read c s m _ _ ih => exact .readReg c s m _ ih | write c s m v _ _ ih => exact .writeReg c s m v _ ih
theorem bind_assoc {eff : Type} [Effect eff] {α β γ : Type} (a : FreeM eff α) (f : α → FreeM eff β) (g : β → FreeM eff γ) : FreeM.bind (FreeM.bind a f) g = FreeM.bind a (fun x => FreeM.bind (f x) g) := by induction a with | pure => rfl | impure c k ih => exact congrArg (FreeM.impure c) (funext ih)
theorem run_lift {α β : Type} (a : SailM α) (f : α → SailME β β) : SailME.run (FreeM.bind (liftM a) f) = FreeM.bind a (fun x => SailME.run (f x)) := by induction a with | pure => rfl | impure c k ih => exact congrArg (FreeM.impure c) (funext ih)
theorem run_bind {α β : Type} {st mid fin : RV32Sail.Machine × Bytes} {val : α} {res : β} {act : SailM α} {cont : α → SailME β β} (h1 : DataExec cfg act st val mid) (h2 : DataExec cfg (SailME.run (cont val)) mid res fin) : DataExec cfg (SailME.run (FreeM.bind (liftM act) cont)) st res fin := by rw [run_lift]; exact DataExec.bind h1 h2
theorem SysOnly.bind {α β : Type} {a : SailM α} {f : α → SailM β} {v : α} {w : β} (h1 : SysOnly cfg a v) (h2 : SysOnly cfg (f v) w) : SysOnly cfg (a >>= f) w := by induction h1 with | done => exact h2 | readSys hr sep _ ih => exact .readSys hr sep (ih h2)
theorem sys_run_bind {α β : Type} {val : α} {res : β} {act : SailM α} {cont : α → SailME β β} (h1 : SysOnly cfg act val) (h2 : SysOnly cfg (SailME.run (cont val)) res) : SysOnly cfg (SailME.run (FreeM.bind (liftM act) cont)) res := by rw [run_lift]; exact SysOnly.bind h1 h2
theorem SysOnly.toData {α : Type} {act : SailM α} {v : α} (h : SysOnly cfg act v) (st : RV32Sail.Machine × Bytes) : DataExec cfg act st v st := by induction h with | done => exact .done | readSys hr _ _ ih => exact .readSys _ _ hr _ ih
theorem SysOnly.unique {α : Type} {act : SailM α} {v1 v2 : α} {st fin : RV32Sail.Machine × Bytes} (h1 : SysOnly cfg act v1) (h2 : DataExec cfg act st v2 fin) : v1 = v2 ∧ st = fin := by
  generalize eq : act = a at h2
  induction h1 generalizing a with
  | done => subst a; cases h2; exact ⟨rfl, rfl⟩
  | readSys hr sep _ ih => cases h2 with
    | readReg c s m _ _ => cases eq; cases s; exact absurd (by simp [m]) (sep c)
    | readSys _ _ hr' _ rest => cases eq; rw [hr] at hr'; cases hr'; exact ih _ rfl rest
    | _ => cases eq
theorem sep_cfg {r : Register} (hr : r = .pma_regions ∨ r = .pmpcfg_n ∨ r = .pmpaddr_n) (c : Cell) : c.port.map Port.name ≠ some r := by
  rcases hr with rfl | rfl | rfl <;> cases c with | gpr reg => exact (by decide +kernel : ∀ reg : Reg, (port reg).map Port.name ≠ some _) reg | _ => decide +kernel
def routeWriteQuery (address : BitVec 34) (width : Nat) : SailM Bool := do
  let clint ← clintQuery address width; let start := BitVec.toNatInt address
  pure (clint || (((201326592 ≤b start) && (start + width ≤b 201326624)) || ((← within_htif_writable (.Physaddr address) width) && (width ≤b 8))))
def routeWrite : CtrlMem.IsIO := fun (.Physaddr addr) width => routeWriteQuery addr width
theorem route_ram_data (addr : BitVec 34) (w : Nat) (hlo : addr.toNat < 33554432) (st : RV32Sail.Machine × Bytes) :
    DataExec cfg (SingleChunk.route (.Physaddr addr) w) st false st ∧ DataExec cfg (routeWrite (.Physaddr addr) w) st false st := by
  have hc : ((33554432 ≤b BitVec.toNatInt addr) && (BitVec.toNatInt addr + w ≤b 33603584)) = false := by change ((33554432 ≤b (addr.toNat : Int)) && _) = false; rw [decide_eq_false (by omega), Bool.false_and]
  have hs : ((201326592 ≤b BitVec.toNatInt addr) && (BitVec.toNatInt addr + w ≤b 201326624)) = false := by change ((201326592 ≤b (addr.toNat : Int)) && _) = false; rw [decide_eq_false (by omega), Bool.false_and]
  have hcl : DataExec cfg (clintQuery addr w) st false st := .readSys .mhartid 0#32 rfl _ (by dsimp only; rw [hc]; simp only [FreeM.bind, ite_self]; exact .done)
  exact ⟨by unfold SingleChunk.route routeQuery; apply DataExec.bind hcl; dsimp only; rw [hs]; exact .readSys .htif_tohost_base none rfl _ (by simp only [pure, FreeM.bind, Bool.false_or, Bool.false_and]; exact .done),
         by unfold routeWrite routeWriteQuery; apply DataExec.bind hcl; dsimp only; rw [hs]; exact .readSys .htif_tohost_base none rfl _ (by simp only [pure, FreeM.bind, Bool.false_or, Bool.false_and]; exact .done)⟩
private theorem to_bytes_round {w : Nat} (ok : w = 1 ∨ w = 4) (v : BitVec (8 * w)) : vecbytes_to_bitvec (to_bytes_le (n := w) v) = v := by
  rcases ok with rfl | rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [vecbytes_to_bitvec, to_bytes_le, Id.run, bind, pure, forIn, forIn', IntRange.forIn']
    rw [IntRange.forIn'.loop, dite_eq_left (by decide)]; simp only [bind]; rw [IntRange.forIn'.loop, dite_eq_right (by decide)]
    change (BitVec.zero 8 ||| (BitVec.zeroExtend 8 (BitVec.extractLsb' 0 8 v) <<< 0)).getLsbD i = v.getLsbD i; simp [BitVec.zeroExtend, hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; have hlt : i < 32 := hi; simp only [vecbytes_to_bitvec, to_bytes_le, Id.run, bind, pure, forIn, forIn', IntRange.forIn']
    iterate 4 (rw [IntRange.forIn'.loop, dite_eq_left (by decide)]; simp only [bind])
    rw [IntRange.forIn'.loop, dite_eq_right (by decide)]
    change ((((BitVec.zero 32 ||| (BitVec.zeroExtend 32 (BitVec.extractLsb' 0 8 v) <<< 0)) ||| (BitVec.zeroExtend 32 (BitVec.extractLsb' 8 8 v) <<< 8)) |||
        (BitVec.zeroExtend 32 (BitVec.extractLsb' 16 8 v) <<< 16)) ||| (BitVec.zeroExtend 32 (BitVec.extractLsb' 24 8 v) <<< 24)).getLsbD i = v.getLsbD i
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', decide_eq_true hlt, Bool.true_and]
    by_cases h8 : i < 8; · simp [h8, hlt, show i < 16 by omega, show i < 24 by omega]
    by_cases h16 : i < 16; · simp [h8, h16, show i < 24 by omega, show i - 8 < 8 by omega, show i - 8 < 32 by omega, show 8 + (i - 8) = i by omega]
    by_cases h24 : i < 24; · simp [h8, h16, h24, show ¬ i - 8 < 8 by omega, show i - 16 < 8 by omega, show i - 16 < 32 by omega, show 16 + (i - 16) = i by omega]
    simp [h8, h16, h24, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega, show i - 24 < 8 by omega, show i - 24 < 32 by omega, show 24 + (i - 24) = i by omega]
theorem ram_rw_data (addr : BitVec 34) {w : Nat} (ok : w = 1 ∨ w = 4) (val : BitVec (8 * w)) (st : RV32Sail.Machine × Bytes) :
    DataExec cfg (Functions.read_ram .Read_plain (.Load .Data) (.Physaddr addr) w false) st (busReadBytes st.2 addr w, ()) st ∧
    DataExec cfg (Functions.write_ram .Write_plain (.Store .Data) (.Physaddr addr) w val ()) st true (st.1, busWriteBytes st.2 addr w val) := by
  refine ⟨?_, ?_⟩
  · let req : MemRequest := ⟨.AK_Read (.Read_plain, .Load .Data), addr, (), w, 0⟩
    have hraw : Functions.read_ram .Read_plain (.Load .Data) (.Physaddr addr) w false = FreeM.impure (.inl (.ok (.memRead req))) (RamEffect.resumeRead (width := w)) :=
      congrArg (fun k : RamEffect.Reply w → RamEffect.Output w => (FreeM.impure (.inl (.ok (.memRead req))) k : RamEffect.Output w)) (funext fun r => by cases r with | ok p => cases p; rfl | error a => cases a; rfl)
    rw [hraw]; refine .memRead req ok rfl rfl _ ?_; rw [RamEffect.success (width := w) (by rcases ok with rfl | rfl <;> simp)]; exact .done
  · let req : MemRequest := ⟨.AK_Write (.Write_plain, .Store .Data), addr, (), w, 0⟩
    change DataExec cfg (FreeM.impure (.inl (.ok (.memWrite req (vecbytes_to_bitvec (to_bytes_le (n := w) val)) 0))) _) _ _ _; rw [to_bytes_round ok val]; exact .memWrite req val 0 ok rfl rfl _ .done
def dataPma (writable : Bool) : PMA := ⟨.MainMemory, true, true, false, true, writable, true, true, ⟨some .AlignmentException, some .AlignmentException, .AccessFault, .AccessFault⟩, .AMONone, .RsrvNone, false, false, false, 0, 0⟩
def pmaRegion (base size : BitVec 64) (attrs : PMA) : PMA_Region := ⟨base, size, attrs, false⟩
def rwDataWindow : PMA_Region := pmaRegion 0x2f000#64 0x41000#64 (dataPma true)
def roSnapshotWindow : PMA_Region := pmaRegion 0x60000#64 0x1000#64 (dataPma false)
def rxCodeWindow : PMA_Region := pmaRegion 0x10000#64 0x10000#64 (Functions.StrictPma.code true)
theorem range_hit (base size : BitVec 64) (attrs : PMA) (tail : List PMA_Region) (addr : BitVec 34) (w : Nat) (ok : w = 1 ∨ w = 4)
    (hlim : base.toNat + size.toNat < 2^64) (low : base.toNat ≤ addr.toNat) (high : addr.toNat + w ≤ base.toNat + size.toNat) : matching_pma_region (pmaRegion base size attrs :: tail) (.Physaddr addr) w = some (pmaRegion base size attrs) := by
  have bnat : (zero_extend (m := 64) addr).toNat = addr.toNat := BitVec.toNat_setWidth_of_le (b := addr) (w' := 64) (by decide)
  have wnat : (to_bits (l := 64) w).toNat = w := by rcases ok with rfl | rfl <;> rfl
  have sum : (zero_extend (m := 64) addr + to_bits (l := 64) w).toNat = addr.toNat + w := by rw [BitVec.toNat_add_of_lt (by rw [bnat, wnat]; omega), bnat, wnat]
  have s1 : (zero_extend (m := 64) addr - base).toNat = addr.toNat - base.toNat := by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [bnat]; exact low)), bnat]
  have s2 : (zero_extend (m := 64) addr + to_bits (l := 64) w - base).toNat = addr.toNat + w - base.toNat := by rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [sum]; omega)), sum]
  have fits : range_subset (zero_extend (m := 64) addr) (to_bits (l := 64) w) base size = true := by
    unfold range_subset zopz0zIzJ_u; simp only [BitVec.toNatInt, s1, s2, show (base + size - base).toNat = size.toNat by rw [BitVec.add_comm, BitVec.add_sub_cancel]]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Int.ofNat_le.mpr (by omega)), Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Int.ofNat_le.mpr (by omega)), decide_eq_true (Int.ofNat_le.mpr (by omega))⟩⟩
  simp only [matching_pma_region, matching_pma_region_bits_range, bits_of_physaddr, pmaRegion, fits]; rfl
theorem pmp_sys (access : CtrlMem.Access) (addr : BitVec 34) (w : Nat) (ok : w = 1 ∨ w = 4)
    (low : Functions.StrictPmp.lower cfg.pmpaddr[0]! ≤ addr.toNat) (high : addr.toNat + w ≤ Functions.StrictPmp.upper cfg.pmpaddr[0]!) (res : Option ExceptionType)
    (hc : (cfg.pmpcfg[0]! = 0x9b#8 ∧ (access = .Load .Data ∨ access = .Store .Data) ∧ res = none) ∨ ((cfg.pmpcfg[0]! = 0x99#8 ∨ cfg.pmpcfg[0]! = 0x9d#8) ∧ access = .Store .Data ∧ res = some (.E_SAMO_Access_Fault ()))) :
    SysOnly cfg (Functions.StrictPmp.pmpCheck (.Physaddr addr) w access .Machine) res := by
  have hm : pmpRangeMatch (Functions.StrictPmp.lower cfg.pmpaddr[0]!) (Functions.StrictPmp.upper cfg.pmpaddr[0]!) addr.toNat (to_bits (l := 32) w).toNat = .PMP_Match := by rcases ok with rfl | rfl <;> exact Functions.StrictPmp.region _ _ low high (by decide)
  have fin : Functions.StrictPmp.FirstEntry cfg.pmpcfg cfg.pmpaddr res (Functions.StrictPmp.pmpCheck (.Physaddr addr) w access .Machine) := by
    simp only [Functions.StrictPmp.pmpCheck, forIn, forIn', IntRange.forIn']; rw [IntRange.forIn'.loop, dite_eq_left (by decide)]
    apply Functions.StrictPmp.ReadThen.step; apply Functions.StrictPmp.ReadThen.step; apply Functions.StrictPmp.ReadThen.step; simp only [Int.toNat_zero, FreeM.bind, pure, bind]
    rcases hc with ⟨h0, hacc, rfl⟩ | ⟨h0, rfl, rfl⟩
    · have hi : cfg.pmpcfg[(0 : Int)]! = 0x9b#8 := h0; rcases hacc with rfl | rfl <;> (simp only [hi, h0]; (conv => lhs; arg 1; arg 1; arg 1; whnf); erw [hm]; rfl)
    · rcases h0 with h0 | h0
      · have hi : cfg.pmpcfg[(0 : Int)]! = 0x99#8 := h0; simp only [hi, h0]; (conv => lhs; arg 1; arg 1; arg 1; whnf); erw [hm]; rfl
      · have hi : cfg.pmpcfg[(0 : Int)]! = 0x9d#8 := h0; simp only [hi, h0]; (conv => lhs; arg 1; arg 1; arg 1; whnf); erw [hm]; rfl
  obtain ⟨_, h1, m1⟩ := Functions.StrictPmp.ReadThen.expose fin; obtain ⟨_, h2, m2⟩ := Functions.StrictPmp.ReadThen.expose m1; obtain ⟨_, h3, m3⟩ := Functions.StrictPmp.ReadThen.expose m2
  rw [h1]; apply SysOnly.readSys (r := .pmpcfg_n) rfl (sep_cfg (.inr (.inl rfl))); rw [h2]; apply SysOnly.readSys (r := .pmpcfg_n) rfl (sep_cfg (.inr (.inl rfl)))
  rw [h3]; apply SysOnly.readSys (r := .pmpaddr_n) rfl (sep_cfg (.inr (.inr rfl))); rw [m3]; exact .done
structure DataRegion (cfg : SysConfig) (base size : BitVec 64) (writable : Bool) : Prop where
  pmaBound : base.toNat + size.toNat ≤ 33554432
  pmaHit : ∀ (addr : BitVec 34) (w : Nat), (w = 1 ∨ w = 4) → base.toNat ≤ addr.toNat → addr.toNat + w ≤ base.toNat + size.toNat → ∃ rBase rSize rAttrs, matching_pma_region cfg.pma (.Physaddr addr) w = some (pmaRegion rBase rSize rAttrs) ∧ rAttrs.readable = true ∧ rAttrs.misaligned_atomicity_granule_size_exp = 0 ∧ (writable = true → rAttrs.writable = true)
  pmpLoad : ∀ (addr : BitVec 34) (w : Nat), (w = 1 ∨ w = 4) → base.toNat ≤ addr.toNat → addr.toNat + w ≤ base.toNat + size.toNat → SysOnly cfg (Functions.StrictPmp.pmpCheck (.Physaddr addr) w (.Load .Data) .Machine) none
  pmpStore : writable = true → ∀ (addr : BitVec 34) (w : Nat), (w = 1 ∨ w = 4) → base.toNat ≤ addr.toNat → addr.toNat + w ≤ base.toNat + size.toNat → SysOnly cfg (Functions.StrictPmp.pmpCheck (.Physaddr addr) w (.Store .Data) .Machine) none
structure DataWindow (cfg : SysConfig) (base size : BitVec 64) (attrs : PMA) where
  pmaHead : ∃ tail, cfg.pma = pmaRegion base size attrs :: tail
  pmaBound : base.toNat + size.toNat ≤ 33554432
  attrsOk : attrs.readable = true ∧ attrs.misaligned_atomicity_granule_size_exp = 0 ∧ attrs.misaligned_exceptions.load_store = some .AlignmentException
  pmpRW : cfg.pmpcfg[0]! = 0x9b#8 ∧ Functions.StrictPmp.lower cfg.pmpaddr[0]! ≤ base.toNat ∧ base.toNat + size.toNat ≤ Functions.StrictPmp.upper cfg.pmpaddr[0]!
theorem DataWindow.toRegion (win : DataWindow cfg base size attrs) (w : Bool) (hw : w = true → attrs.writable = true) : DataRegion cfg base size w := by
  obtain ⟨tail, hpma⟩ := win.pmaHead
  exact ⟨win.pmaBound, fun a k ok lo hi => ⟨base, size, attrs, hpma ▸ range_hit base size attrs tail a k ok (by have := win.pmaBound; omega) lo hi, win.attrsOk.1, win.attrsOk.2.1, hw⟩,
    fun a k ok lo hi => pmp_sys (.Load .Data) a k ok (by have := win.pmpRW; omega) (by have := win.pmpRW; omega) none (.inl ⟨win.pmpRW.1, .inl rfl, rfl⟩),
    fun _ a k ok lo hi => pmp_sys (.Store .Data) a k ok (by have := win.pmpRW; omega) (by have := win.pmpRW; omega) none (.inl ⟨win.pmpRW.1, .inr rfl, rfl⟩)⟩
private theorem pma_check_hit {rBase rSize : BitVec 64} {rAttrs : PMA} (access : CtrlMem.Access) (addr : BitVec 34) (w : Nat) (hAlign : addr.toNat % w = 0)
    (hit : matching_pma_region cfg.pma (.Physaddr addr) w = some (pmaRegion rBase rSize rAttrs))
    (hacc : (access = .Load .Data ∧ rAttrs.readable = true) ∨ (access = .Store .Data ∧ rAttrs.writable = true)) :
    SysOnly cfg (Functions.StrictPma.check_pma_with_pmp_priority access .PBMT_PMA .Machine (.Physaddr addr) w false) (.Ok ⟨.CannotSplit, 0⟩) := by
  unfold Functions.StrictPma.check_pma_with_pmp_priority Functions.StrictPma.pmaCheck; apply SysOnly.readSys (r := .pma_regions) rfl (sep_cfg (.inl rfl))
  simp only [FreeM.bind, PreSail.instMonadLiftPreSailMPreSailME.lift, pure, bind, hit, override_PMA]; dsimp only [pmaRegion]
  have hal : Functions.StrictPma.is_aligned_paddr (.Physaddr addr) w = true := by unfold Functions.StrictPma.is_aligned_paddr; dsimp only; rw [show Int.tmod (BitVec.toNatInt addr) w = 0 by change Int.ofNat (addr.toNat % w) = 0; rw [hAlign]; rfl]; rfl
  rcases hacc with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> (simp only [h, LeanRV32D.not, assert, Functions.StrictPma.mag_pma_check, hal, is_mag_applicable_access, FreeM.bind, pure, bind]; exact .done)
theorem pma_check_err {rBase rSize : BitVec 64} {rAttrs : PMA} (access : CtrlMem.Access) (addr : BitVec 34) (w : Nat)
    (hit : matching_pma_region cfg.pma (.Physaddr addr) w = some (pmaRegion rBase rSize rAttrs)) (res : Result Phys_Mem_Access_Info ExceptionType)
    (hcase : (access = .Store .Data ∧ rAttrs.writable = false ∧ (∃ e, SysOnly cfg (Functions.StrictPmp.pmpCheck (.Physaddr addr) w (.Store .Data) .Machine) e ∧ (e = none ∨ e = some (.E_SAMO_Access_Fault ()))) ∧ res = .Err (.E_SAMO_Access_Fault ())) ∨
      ((access = .Load .Data ∧ rAttrs.readable = true ∧ res = .Err (.E_Load_Addr_Align ()) ∨ access = .Store .Data ∧ rAttrs.writable = true ∧ res = .Err (.E_SAMO_Addr_Align ())) ∧
        rAttrs.misaligned_atomicity_granule_size_exp = 0 ∧ rAttrs.misaligned_exceptions.load_store = some .AlignmentException ∧ addr.toNat % w ≠ 0 ∧ SysOnly cfg (Functions.StrictPmp.pmpCheck (.Physaddr addr) w access .Machine) none)) :
    SysOnly cfg (Functions.StrictPma.check_pma_with_pmp_priority access .PBMT_PMA .Machine (.Physaddr addr) w false) res := by
  unfold Functions.StrictPma.check_pma_with_pmp_priority Functions.StrictPma.pmaCheck; apply SysOnly.readSys (r := .pma_regions) rfl (sep_cfg (.inl rfl))
  simp only [FreeM.bind, PreSail.instMonadLiftPreSailMPreSailME.lift, pure, bind, hit, override_PMA]; dsimp only [pmaRegion]
  rcases hcase with ⟨rfl, hnw, ⟨e, hpmp, he⟩, rfl⟩ | ⟨hacc, hmag, hmis, hmisal, hpmp⟩
  · simp only [hnw, LeanRV32D.not, assert, accessFaultFromAccessType, pure]
    exact SysOnly.bind (v := (Result.Err (.E_SAMO_Access_Fault ()) : Result Phys_Mem_Access_Info ExceptionType)) .done (SysOnly.bind hpmp (by rcases he with rfl | rfl <;> exact .done))
  · have hal : Functions.StrictPma.is_aligned_paddr (.Physaddr addr) w = false := by unfold Functions.StrictPma.is_aligned_paddr; exact decide_eq_false (fun h => hmisal (Int.ofNat.inj h))
    have hmag0 : Functions.StrictPma.within_pma_mag rAttrs (.Physaddr addr) w false = false := by simp only [Functions.StrictPma.within_pma_mag, mag_of_pma, hmag]; rfl
    rcases hacc with ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩ <;> (
      simp only [h, LeanRV32D.not, assert, Functions.StrictPma.mag_pma_check, hal, is_mag_applicable_access, is_vector_access, hmag0, Bool.and_false, Bool.false_or, pma_misaligned_exception, hmis, alignmentFaultFromAccessType, pure]
      exact SysOnly.bind (v := (Result.Err _ : Result Phys_Mem_Access_Info ExceptionType)) .done (SysOnly.bind hpmp .done))

structure BusHooks where
  walk : Functions.BareFetch.Walk
  guest : Functions.BareFetch.Guest
  fault : Functions.BareFetch.Fault
  devRead : SingleChunk.IORead
  devWrite : CtrlMem.IOWrite
  physCheck : CtrlMem.CheckPmaPmp
  loadRes : CtrlMem.LoadRes
  matchRes : CtrlMem.MatchRes
def noTriggerBefore : CtrlMem.TriggerBefore := fun _ _ _ => pure none
def noTriggerAfter : CtrlMem.TriggerAfter := fun _ _ _ => pure ()
def bareTranslate (h : BusHooks) : CtrlMem.Translate := Functions.BareFetch.translateAddr h.walk h.guest h.fault
def dataMemRead (h : BusHooks) : CtrlMem.MemReadFn := fun acc pbmt priv addr w aq rl res => if aq || rl || res then throw Sail.Error.Exit else MemoryRead.plain h.devRead acc pbmt priv addr w
def dataMemWriteEA : CtrlMem.MemWriteEAFn := CtrlMem.memWriteEA Functions.StrictPma.check_pma_with_pmp_priority Split.splitRead Functions.StrictPmp.pmpCheck routeWrite Functions.write_ram_ea
def dataMemWriteValue (h : BusHooks) : CtrlMem.MemWriteFn := CtrlMem.memWriteValue (CtrlMem.checkedMemWrite Functions.StrictPma.check_pma_with_pmp_priority Split.splitRead Functions.StrictPmp.pmpCheck routeWrite h.devWrite Functions.write_ram)
def sailLoad (h : BusHooks) := CtrlMem.loadProfile (CtrlMem.vmemRead noTriggerBefore noTriggerAfter h.loadRes (bareTranslate h) (dataMemRead h))
def sailStore (h : BusHooks) := CtrlMem.storeProfile (CtrlMem.vmemWrite noTriggerBefore h.matchRes (bareTranslate h) h.physCheck dataMemWriteEA (dataMemWriteValue h))
private theorem orderOne : misaligned_order 1 = (0, 0, 1) := rfl
private theorem dummyAssert : LeanRV32D.assert true "loop dummy assert" = pure () := rfl
private theorem wkPlain : write_kind_of_flags false false false = pure .Write_plain := rfl
private theorem hdecFalse : sys_misaligned_order_decreasing = false := rfl
private theorem h01False : ((0 : Int) == 1) = false := rfl
private theorem h11True : (((0 : Int) + 1) == 1) = true := rfl
private theorem h0gtFalse : ((0 : Int) >b 0) = false := rfl
private theorem offZero (addr : BitVec 34) (w : Int) : BitVec.addInt addr ((↑(0 : Nat) : Int) * w) = addr := by rw [Int.natCast_zero, Int.zero_mul]; exact BitVec.add_zero addr
private theorem extr_id {w : Nat} (ok : w = 1 ∨ w = 4) (v : BitVec (8 * w)) : BitVec.setWidth (8 * w) (Sail.BitVec.extractLsb v (8 * w - 1) 0) = v := by rcases ok with rfl | rfl <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [Sail.BitVec.extractLsb, hi])
private theorem zext34_32 (a : BitVec 32) : (a.zeroExtend 34).setWidth 32 = a := by rw [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
private theorem pm_pa0 (a : BitVec 32) : pm_transform_PA (.Virtaddr a) 0 = .Virtaddr a := congrArg virtaddr.Virtaddr (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb, Functions.xlen, hi])

local macro "chunkPreamble" hp:ident hm:ident hr:ident hAlign:ident : tactic => `(tactic| (
  simp only [bind, bind_assoc]; apply run_bind $hp; dsimp only [pure, FreeM.bind]; rw [Split.aligned _ _ 0 .CannotSplit $hAlign]; apply run_bind .done
  simp only [SingleChunk.tailRead, orderOne, RamEffect.fetchFlags, wkPlain, dummyAssert, bits_of_physaddr, Int.toNat_zero, Int.toNat_one, offZero, untilFuelM, untilFuelM.go.eq_2, bind, pure, FreeM.bind, bind_assoc]
  apply run_bind .done; apply run_bind .done; apply run_bind $hm; dsimp only; simp only [bind_assoc, Int.toNat_natCast]; apply run_bind $hr))

variable (h : BusHooks)

private theorem singleReadData {wr : Bool} (reg : DataRegion cfg base size wr) (addr : BitVec 34) (w : Nat) (ok : w = 1 ∨ w = 4) (inLo : base.toNat ≤ addr.toNat) (inHi : addr.toNat + w ≤ base.toNat + size.toNat) (hAlign : addr.toNat % w = 0) (st : RV32Sail.Machine × Bytes) :
    DataExec cfg (dataMemRead h (.Load .Data) .PBMT_PMA .Machine (.Physaddr addr) w false false false) st (.Ok (busReadBytes st.2 addr w)) st := by
  obtain ⟨_, _, rAttrs, hit, hR, _, _⟩ := reg.pmaHit addr w ok inLo inHi
  change DataExec cfg (MemoryRead.plain h.devRead (.Load .Data) .PBMT_PMA .Machine (.Physaddr addr) w) _ _ _; rw [MemoryRead.plain_eq]; unfold SingleChunk.checked Checked.prefixRead
  have hp := (pma_check_hit (.Load .Data) addr w hAlign hit (.inl ⟨rfl, hR⟩)).toData st
  have hm := (reg.pmpLoad addr w ok inLo inHi).toData st
  have hr := (route_ram_data (cfg := cfg) addr w (by have := reg.pmaBound; rcases ok with rfl | rfl <;> omega) st).1
  have hstored : ∀ v : BitVec (8 * w), SingleChunk.store w 1 w 0 1 0 false 0 v = pure (v, true, 0) := fun v => by
    rcases ok with rfl | rfl; exact congrArg (fun d => (pure (d, true, 0) : SailME (Checked.Outcome 1) (SingleChunk.State 1 1))) (SingleChunk.fullUpdate v); exact SingleChunk.stored 4 (.inr rfl) v
  refine DataExec.bind (val := .Ok (busReadBytes st.2 addr w, ())) (mid := st) ?_ .done; chunkPreamble hp hm hr hAlign
  simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]; apply run_bind (ram_rw_data (cfg := cfg) addr ok 0 st).1
  erw [hstored (busReadBytes st.2 addr w)]; simp only [pure, FreeM.bind, ↓reduceIte, BitVec.setWidth_eq]; erw [BitVec.setWidth_eq (busReadBytes st.2 addr w)]; exact .done
private theorem singleWriteData {wr : Bool} (reg : DataRegion cfg base size wr) (hw : wr = true) (addr : BitVec 34) (w : Nat) (ok : w = 1 ∨ w = 4) (val : BitVec (8 * w)) (inLo : base.toNat ≤ addr.toNat) (inHi : addr.toNat + w ≤ base.toNat + size.toNat) (hAlign : addr.toNat % w = 0) (st : RV32Sail.Machine × Bytes) :
    DataExec cfg (dataMemWriteEA (.Physaddr addr) w .Machine (.Store .Data) .PBMT_PMA false false false) st (.Ok ()) st ∧
    DataExec cfg (dataMemWriteValue h (.Physaddr addr) w val .Machine (.Store .Data) .PBMT_PMA false false false) st (.Ok true) (st.1, busWriteBytes st.2 addr w val) := by
  obtain ⟨_, _, rAttrs, hit, _, _, hW⟩ := reg.pmaHit addr w ok inLo inHi
  have hp := (pma_check_hit (.Store .Data) addr w hAlign hit (.inr ⟨rfl, hW hw⟩)).toData st
  have hm := (reg.pmpStore hw addr w ok inLo inHi).toData st
  have hr := (route_ram_data (cfg := cfg) addr w (by have := reg.pmaBound; rcases ok with rfl | rfl <;> omega) st).2
  refine ⟨by unfold dataMemWriteEA CtrlMem.memWriteEA; chunkPreamble hp hm hr hAlign; simp only [LeanRV32D.not, Bool.not_false, ↓reduceIte]; apply run_bind (.memAnnounce ⟨.AK_Write (.Write_plain, .Store .Data), addr, (), w, 0⟩ rfl _ .done); exact .done, ?_⟩
  unfold dataMemWriteValue CtrlMem.memWriteValue CtrlMem.memWriteValuePrivMeta CtrlMem.checkedMemWrite; refine DataExec.bind (val := .Ok true) (mid := (st.1, busWriteBytes st.2 addr w val)) ?_ .done; chunkPreamble hp hm hr hAlign
  simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]; rcases ok with rfl | rfl <;> (erw [extr_id (by decide) val]; apply run_bind (ram_rw_data (cfg := cfg) addr (by decide) val st).2; exact .done)
private theorem bareTranslate_M (v : BitVec 32) (acc : CtrlMem.Access) (hacc : acc = .Load .Data ∨ acc = .Store .Data) (st : RV32Sail.Machine × Bytes) :
    DataExec cfg (bareTranslate h (.Virtaddr v) acc .Machine) st (.Ok (.Physaddr (v.zeroExtend 34), .PBMT_PMA, ())) st := by
  unfold bareTranslate; rcases hacc with rfl | rfl <;> (
    apply DataExec.readSys .misa 0x4014112d#32 rfl; apply DataExec.readSys .cur_privilege .Machine rfl; apply DataExec.readSys .senvcfg 0#64 rfl
    apply DataExec.readSys .menvcfg 0#64 rfl; apply DataExec.readSys .senvcfg 0#64 rfl; apply DataExec.readSys .cur_privilege .Machine rfl; apply DataExec.readSys .misa 0x4014112d#32 rfl; exact .done)
private theorem splitOnPage_ok (v : BitVec 32) {w : Nat} (ok : w = 1 ∨ w = 4) (hAlign : v.toNat % w = 0) : CtrlMem.strictSplitOnPage v w = pure ((w : Int), 0) := by
  have hmask : Sail.BitVec.updateSubrange (ones (n := 32)) ((Functions.pagesize_bits : Int) -i 1) 0 (zeros (n := ((12 -i 1) -i (0 -i 1)))) = 0xfffff000#32 := rfl
  have heq : (v &&& 0xfffff000#32) = (BitVec.subInt (BitVec.addInt v (w : Int)) 1 &&& 0xfffff000#32) := by
    rcases ok with rfl | rfl
    · rw [show BitVec.subInt (BitVec.addInt v (1 : Nat)) 1 = v by change (v + 1#32) - 1#32 = v; rw [BitVec.add_sub_cancel]]
    · rw [show BitVec.subInt (BitVec.addInt v (4 : Nat)) 1 = v + 3#32 by change (v + 4#32) - 1#32 = v + 3#32; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]
      by_cases h12 : i < 12
      · simp [(by decide +kernel : ∀ k : Fin 12, (0xfffff000#32).getLsbD k.val = false) ⟨i, h12⟩]
      · have hlt := v.isLt; have hsum : (v + 3#32).toNat = v.toNat + 3 := BitVec.toNat_add_of_lt (by rw [show (3#32).toNat = 3 by rfl]; omega)
        have hpow : 2 ^ i = 4096 * 2 ^ (i - 12) := by rw [show (4096 : Nat) = 2 ^ 12 by rfl, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [show v.getLsbD i = (v + 3#32).getLsbD i by rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hsum, hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, show (v.toNat + 3) / 4096 = v.toNat / 4096 by omega]]
  unfold CtrlMem.strictSplitOnPage; dsimp only; erw [hmask]; rw [heq]
  have hrefl : Nat.beq (BitVec.subInt (BitVec.addInt v (w : Int)) 1 &&& 0xfffff000#32).toNat (BitVec.subInt (BitVec.addInt v (w : Int)) 1 &&& 0xfffff000#32).toNat = true := Nat.beq_refl _
  change (if Nat.beq _ _ = true then pure ((w : Int), 0) else _) = _; rw [hrefl]; rfl
private theorem aligned_vaddr_ok (v : BitVec 32) {w : Nat} (hAlign : v.toNat % w = 0) : CtrlMem.strictIsAlignedVaddr (.Virtaddr v) w = true := by
  unfold CtrlMem.strictIsAlignedVaddr; dsimp only; rw [show Int.tmod (BitVec.toNatInt v) w = 0 by change Int.ofNat (v.toNat % w) = 0; rw [hAlign]; rfl]; rfl
private theorem vmem_prefix (acc : CtrlMem.Access) (hacc : acc = .Load .Data ∨ acc = .Store .Data) (src : Reg) (off : BitVec 32) (w : Nat) (st : RV32Sail.Machine × Bytes) :
    let info : AccessInfo := ⟨.Machine, 0, false⟩
    DataExec cfg (CtrlMem.strictDefaultAccessInfo acc) st info st ∧ DataExec cfg (CtrlMem.strictGetTransformedDataAddr (index src) off acc info w) st (.Ext_DataAddr_OK (.Virtaddr ((st.1.cpu.read src).toBitVec + off))) st := by
  refine ⟨by unfold CtrlMem.strictDefaultAccessInfo; apply DataExec.readSys .mstatus 0#64 rfl; apply DataExec.readSys .cur_privilege .Machine rfl; rcases hacc with rfl | rfl <;> exact .done, ?_⟩
  unfold CtrlMem.strictGetTransformedDataAddr ext_data_get_addr; simp only [bind, bind_assoc]; apply DataExec.bind (liftClock ((read st.1.cpu src).liftClock st.1.pending))
  dsimp only [bind, pure, FreeM.bind, CtrlMem.strictTransformEA]; apply DataExec.readSys .misa 0x4014112d#32 rfl; change DataExec cfg (pure (Ext_DataAddr_Check.Ext_DataAddr_OK (pm_transform_PA _ 0))) _ _ _; rw [pm_pa0]; exact .done

local macro "vmemHead" addr:ident hAlign:ident ok:ident hgt:ident hadd0:ident : tactic => `(tactic| (
  simp only [bind, bind_assoc]; apply run_bind .done; apply run_bind (.readSys .cur_privilege .Machine rfl _ .done); apply run_bind (by change DataExec _ (pure none) _ _ _; exact .done)
  dsimp only; rw [aligned_vaddr_ok $addr $hAlign]; simp only [LeanRV32D.not, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bits_of_virtaddr]
  apply run_bind (by rw [splitOnPage_ok $addr $ok $hAlign]; exact .done); apply run_bind (by change DataExec _ (CtrlMem.strictIsVmemActive .Machine) _ false _; exact .readSys .misa 0x4014112d#32 rfl _ .done)
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, FreeM.bind, pure, forIn, forIn', IntRange.forIn']; rw [IntRange.forIn'.loop, dite_eq_left (by decide)]
  simp only [bind, pure, hdecFalse, h01False, Bool.false_eq_true, ↓reduceIte, $hgt:ident, $hadd0:ident, bind_assoc]; apply run_bind (.readSys .misa 0x4014112d#32 rfl _ (by change DataExec _ (pure (pm_transform_PA _ 0)) _ _ _; rw [pm_pa0]; exact .done))))

private theorem vmem_step {wr : Bool} (reg : DataRegion cfg base size wr) (src : Reg) (off : BitVec 32) (w : Nat) (ok : w = 1 ∨ w = 4) (st : RV32Sail.Machine × Bytes)
    (inLo : base.toNat ≤ (st.1.cpu.read src + UInt32.ofBitVec off).toNat) (inHi : (st.1.cpu.read src + UInt32.ofBitVec off).toNat + w ≤ base.toNat + size.toNat) (hAlign : (st.1.cpu.read src + UInt32.ofBitVec off).toNat % w = 0) :
    let addr : BitVec 32 := (st.1.cpu.read src).toBitVec + off
    DataExec cfg (CtrlMem.vmemRead noTriggerBefore noTriggerAfter h.loadRes (bareTranslate h) (dataMemRead h) (index src) off w (.Load .Data) false false false) st (.Ok (busReadBytes st.2 (addr.zeroExtend 34) w)) st ∧
    ∀ (_hw : wr = true) (val : BitVec (8 * w)), DataExec cfg (CtrlMem.vmemWrite noTriggerBefore h.matchRes (bareTranslate h) h.physCheck dataMemWriteEA (dataMemWriteValue h) (index src) off w val (.Store .Data) false false false) st (.Ok true) (st.1, busWriteBytes st.2 (addr.zeroExtend 34) w val) := by
  let addr : BitVec 32 := (st.1.cpu.read src).toBitVec + off; have hpnat : (addr.zeroExtend 34).toNat = (st.1.cpu.read src + UInt32.ofBitVec off).toNat := by change (addr.setWidth 34).toNat = addr.toNat; exact BitVec.toNat_setWidth_of_le (by decide)
  have hgt : ((w : Int) >b 0) = true := by rcases ok with rfl | rfl <;> rfl
  have hadd0 : BitVec.addInt ((st.1.cpu.read src).toBitVec + off) 0 = addr := BitVec.add_zero addr
  refine ⟨?_, ?_⟩
  · unfold CtrlMem.vmemRead CtrlMem.vmemReadExplicit; have hp := vmem_prefix (cfg := cfg) (.Load .Data) (.inl rfl) src off w st
    apply DataExec.bind hp.1; simp only [bind, bind_assoc]; apply run_bind hp.2; dsimp only [FreeM.bind, pure]
    apply run_bind (by
      unfold CtrlMem.vmemReadAddr; vmemHead addr hAlign ok hgt hadd0
      apply run_bind (by unfold CtrlMem.translateAndRead; exact DataExec.bind (bareTranslate_M h addr (.Load .Data) (.inl rfl) st) (DataExec.bind (singleReadData h reg (addr.zeroExtend 34) w ok (hpnat ▸ inLo) (hpnat ▸ inHi) (hpnat ▸ hAlign) st) .done))
      dsimp only [FreeM.bind]; rw [IntRange.forIn'.loop, dite_eq_left (by decide)]; simp only [bind, pure, h11True, ↓reduceIte, Int.sub_self, h0gtFalse, Bool.false_eq_true, FreeM.bind]
      rw [IntRange.forIn'.loop, dite_eq_right (by decide)]; simp only [pure, FreeM.bind]; apply run_bind (.readSys .cur_privilege .Machine rfl _ .done); apply run_bind (by change DataExec cfg (pure ()) _ _ _; exact .done)
      have hupd : Sail.BitVec.updateSubrange (zeros (n := 8 *i w)) ((8 *i (0 +i w)) -i 1) (8 *i 0) (busReadBytes st.2 (addr.zeroExtend 34) w) = busReadBytes st.2 (addr.zeroExtend 34) w := by rcases ok with rfl | rfl <;> (apply BitVec.eq_of_getLsbD_eq; intro i _; simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange'])
      erw [hupd]; exact .done); exact .done
  · intro hw val; unfold CtrlMem.vmemWrite CtrlMem.vmemWriteExplicit; have hp := vmem_prefix (cfg := cfg) (.Store .Data) (.inr rfl) src off w st
    apply DataExec.bind hp.1; simp only [bind, bind_assoc]; apply run_bind hp.2; dsimp only [FreeM.bind, pure]
    apply run_bind (by
      unfold CtrlMem.vmemWriteAddr; vmemHead addr hAlign ok hgt hadd0
      apply run_bind (val := .Ok true) (mid := (st.1, busWriteBytes st.2 (addr.zeroExtend 34) w val)) (by
        unfold CtrlMem.translateAndWrite; apply DataExec.bind (bareTranslate_M h addr (.Store .Data) (.inr rfl) st); simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hsw := singleWriteData h reg hw (addr.zeroExtend 34) w ok val (hpnat ▸ inLo) (hpnat ▸ inHi) (hpnat ▸ hAlign) st
        apply DataExec.bind hsw.1; rcases ok with rfl | rfl <;> (erw [extr_id (by decide) val]; exact DataExec.bind hsw.2 .done))
      dsimp only [FreeM.bind]; simp only [Bool.true_and]; rw [IntRange.forIn'.loop, dite_eq_left (by decide)]
      simp only [bind, pure, h11True, ↓reduceIte, Int.sub_self, h0gtFalse, Bool.false_eq_true, FreeM.bind]; rw [IntRange.forIn'.loop, dite_eq_right (by decide)]; exact .done); exact .done

theorem lbu_region_correct {wr : Bool} (reg : DataRegion cfg base size wr) (cpu : State) (data : Bytes) (stride : UInt32) (src dst : Reg) (imm : BitVec 12) (inLo : base.toNat ≤ (cpu.read src + immWord imm).toNat) (inHi : (cpu.read src + immWord imm).toNat + 1 ≤ base.toNat + size.toNat) :
    DataExec cfg (stepClock (sailLoad h imm (index src) (index dst) true 1)) (⟨cpu, cpu.pc + stride⟩, data) RETIRE_SUCCESS (⟨{ cpu.write dst (data (cpu.read src + immWord imm)).toUInt32 with pc := cpu.pc + stride }, cpu.pc + stride⟩, data) := by
  unfold stepClock sailLoad CtrlMem.loadProfile
  refine DataExec.bind (DataExec.bind .done (DataExec.bind (vmem_step h reg src _ 1 (.inl rfl) (⟨cpu, cpu.pc + stride⟩, data) inLo inHi (by omega)).1 ?_)) (DataExec.bind (liftClock (commitPC _ _)) .done)
  change DataExec cfg (do wX_bits (index dst) (zero_extend (m := 32) (busReadBytes data _ 1)); pure RETIRE_SUCCESS) _ _ _; simp only [busReadBytes, zext34_32]; exact DataExec.bind (liftClock ((write cpu dst _).liftClock (cpu.pc + stride))) .done
theorem lw_region_correct {wr : Bool} (reg : DataRegion cfg base size wr) (cpu : State) (data : Bytes) (stride : UInt32) (src dst : Reg) (imm : BitVec 12) (inLo : base.toNat ≤ (cpu.read src + immWord imm).toNat) (inHi : (cpu.read src + immWord imm).toNat + 4 ≤ base.toNat + size.toNat) (hAlign : (cpu.read src + immWord imm).toNat % 4 = 0) :
    DataExec cfg (stepClock (sailLoad h imm (index src) (index dst) false 4)) (⟨cpu, cpu.pc + stride⟩, data) RETIRE_SUCCESS (⟨{ cpu.write dst (RV32Word.load data (cpu.read src + immWord imm)) with pc := cpu.pc + stride }, cpu.pc + stride⟩, data) := by
  unfold stepClock sailLoad CtrlMem.loadProfile
  refine DataExec.bind (DataExec.bind .done (DataExec.bind (vmem_step h reg src _ 4 (.inr rfl) (⟨cpu, cpu.pc + stride⟩, data) inLo inHi hAlign).1 ?_)) (DataExec.bind (liftClock (commitPC _ _)) .done)
  change DataExec cfg (do wX_bits (index dst) (sign_extend (m := 32) (busReadBytes data _ 4)); pure RETIRE_SUCCESS) _ _ _
  have hsx : ∀ x : BitVec 32, BitVec.signExtend 32 x = x := fun x => BitVec.eq_of_toNat_eq (by
    change (x.toInt % (2 ^ 32 : Nat)).toNat = x.toNat; unfold BitVec.toInt; have hlt := x.isLt; split
    · rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)]; rfl
    · rw [show (x.toNat : Int) - (2 ^ 32 : Nat) = x.toNat + (-1) * (2 ^ 32 : Nat) by omega, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)]; rfl)
  simp only [busReadBytes, zext34_32, sign_extend, Sail.BitVec.signExtend, hsx]; exact DataExec.bind (liftClock ((write cpu dst _).liftClock (cpu.pc + stride))) .done
theorem sb_region_correct (reg : DataRegion cfg base size true) (cpu : State) (data : Bytes) (stride : UInt32) (rs1 rs2 : Reg) (imm : BitVec 12) (inLo : base.toNat ≤ (cpu.read rs1 + immWord imm).toNat) (inHi : (cpu.read rs1 + immWord imm).toNat + 1 ≤ base.toNat + size.toNat) :
    DataExec cfg (stepClock (sailStore h imm (index rs2) (index rs1) 1)) (⟨cpu, cpu.pc + stride⟩, data) RETIRE_SUCCESS (⟨{ cpu with pc := cpu.pc + stride }, cpu.pc + stride⟩, put data (cpu.read rs1 + immWord imm) (cpu.read rs2).toUInt8) := by
  unfold stepClock sailStore CtrlMem.storeProfile
  have hb : UInt8.ofBitVec (BitVec.setWidth 8 (Sail.BitVec.extractLsb (cpu.read rs2).toBitVec 7 0)) = (cpu.read rs2).toUInt8 := by apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [Sail.BitVec.extractLsb, hi]
  exact DataExec.bind (DataExec.bind .done (DataExec.bind (liftClock ((read cpu rs2).liftClock (cpu.pc + stride))) (DataExec.bind .done (DataExec.bind ((vmem_step h reg rs1 _ 1 (.inl rfl) (⟨cpu, cpu.pc + stride⟩, data) inLo inHi (by omega)).2 rfl _) (by simp only [busWriteBytes, zext34_32]; erw [hb]; exact .done))))) (DataExec.bind (liftClock (commitPC _ _)) .done)
theorem sw_region_correct (reg : DataRegion cfg base size true) (cpu : State) (data : Bytes) (stride : UInt32) (rs1 rs2 : Reg) (imm : BitVec 12) (inLo : base.toNat ≤ (cpu.read rs1 + immWord imm).toNat) (inHi : (cpu.read rs1 + immWord imm).toNat + 4 ≤ base.toNat + size.toNat) (hAlign : (cpu.read rs1 + immWord imm).toNat % 4 = 0) :
    DataExec cfg (stepClock (sailStore h imm (index rs2) (index rs1) 4)) (⟨cpu, cpu.pc + stride⟩, data) RETIRE_SUCCESS (⟨{ cpu with pc := cpu.pc + stride }, cpu.pc + stride⟩, RV32Word.store data (cpu.read rs1 + immWord imm) (cpu.read rs2)) := by
  unfold stepClock sailStore CtrlMem.storeProfile
  have hw32 : UInt32.ofBitVec (BitVec.setWidth 32 (Sail.BitVec.extractLsb (cpu.read rs2).toBitVec 31 0)) = cpu.read rs2 := by apply UInt32.toBitVec_inj.mp; exact extr_id (.inr rfl) (cpu.read rs2).toBitVec
  exact DataExec.bind (DataExec.bind .done (DataExec.bind (liftClock ((read cpu rs2).liftClock (cpu.pc + stride))) (DataExec.bind .done (DataExec.bind ((vmem_step h reg rs1 _ 4 (.inr rfl) (⟨cpu, cpu.pc + stride⟩, data) inLo inHi hAlign).2 rfl _) (by simp only [busWriteBytes, zext34_32]; erw [hw32]; exact .done))))) (DataExec.bind (liftClock (commitPC _ _)) .done)
theorem lbu_sail_correct (win : DataWindow cfg base size attrs) (cpu : State) (data : Bytes) (stride : UInt32) (src dst : Reg) (imm : BitVec 12) (inLo : base.toNat ≤ (cpu.read src + immWord imm).toNat) (inHi : (cpu.read src + immWord imm).toNat + 1 ≤ base.toNat + size.toNat) : DataExec cfg (stepClock (sailLoad h imm (index src) (index dst) true 1)) (⟨cpu, cpu.pc + stride⟩, data) RETIRE_SUCCESS (⟨{ cpu.write dst (data (cpu.read src + immWord imm)).toUInt32 with pc := cpu.pc + stride }, cpu.pc + stride⟩, data) := lbu_region_correct h (win.toRegion false (by simp)) cpu data stride src dst imm inLo inHi
theorem lw_sail_correct (win : DataWindow cfg base size attrs) (cpu : State) (data : Bytes) (stride : UInt32) (src dst : Reg) (imm : BitVec 12) (inLo : base.toNat ≤ (cpu.read src + immWord imm).toNat) (inHi : (cpu.read src + immWord imm).toNat + 4 ≤ base.toNat + size.toNat) (hAlign : (cpu.read src + immWord imm).toNat % 4 = 0) : DataExec cfg (stepClock (sailLoad h imm (index src) (index dst) false 4)) (⟨cpu, cpu.pc + stride⟩, data) RETIRE_SUCCESS (⟨{ cpu.write dst (RV32Word.load data (cpu.read src + immWord imm)) with pc := cpu.pc + stride }, cpu.pc + stride⟩, data) := lw_region_correct h (win.toRegion false (by simp)) cpu data stride src dst imm inLo inHi hAlign
theorem sb_sail_correct (win : DataWindow cfg base size attrs) (hw : attrs.writable = true) (cpu : State) (data : Bytes) (stride : UInt32) (rs1 rs2 : Reg) (imm : BitVec 12) (inLo : base.toNat ≤ (cpu.read rs1 + immWord imm).toNat) (inHi : (cpu.read rs1 + immWord imm).toNat + 1 ≤ base.toNat + size.toNat) : DataExec cfg (stepClock (sailStore h imm (index rs2) (index rs1) 1)) (⟨cpu, cpu.pc + stride⟩, data) RETIRE_SUCCESS (⟨{ cpu with pc := cpu.pc + stride }, cpu.pc + stride⟩, put data (cpu.read rs1 + immWord imm) (cpu.read rs2).toUInt8) := sb_region_correct h (win.toRegion true (fun _ => hw)) cpu data stride rs1 rs2 imm inLo inHi
theorem sw_sail_correct (win : DataWindow cfg base size attrs) (hw : attrs.writable = true) (cpu : State) (data : Bytes) (stride : UInt32) (rs1 rs2 : Reg) (imm : BitVec 12) (inLo : base.toNat ≤ (cpu.read rs1 + immWord imm).toNat) (inHi : (cpu.read rs1 + immWord imm).toNat + 4 ≤ base.toNat + size.toNat) (hAlign : (cpu.read rs1 + immWord imm).toNat % 4 = 0) : DataExec cfg (stepClock (sailStore h imm (index rs2) (index rs1) 4)) (⟨cpu, cpu.pc + stride⟩, data) RETIRE_SUCCESS (⟨{ cpu with pc := cpu.pc + stride }, cpu.pc + stride⟩, RV32Word.store data (cpu.read rs1 + immWord imm) (cpu.read rs2)) := sw_region_correct h (win.toRegion true (fun _ => hw)) cpu data stride rs1 rs2 imm inLo inHi hAlign

theorem lbu_matches_permissions (win : DataWindow cfg base size attrs) (fetch : Fetch) (rd wr : Writable) (st : RV32Memory.Machine) (src dst : Reg) (imm : BitVec 12) (noReg : fetchInst fetch st.cpu.pc = none) (noSt : storeAt fetch st.cpu.pc = none) (noStk : stackAt fetch st.cpu.pc = none) (dec : loadAt fetch st.cpu.pc = some ⟨src, dst, immWord imm⟩) (okR : rd (st.cpu.read src + immWord imm) = true) (inLo : base.toNat ≤ (st.cpu.read src + immWord imm).toNat) (inHi : (st.cpu.read src + immWord imm).toNat + 1 ≤ base.toNat + size.toNat) :
    ∃ fin, RV32Permissions.step fetch rd wr st = some fin ∧ DataExec cfg (stepClock (sailLoad h imm (index src) (index dst) true 1)) (⟨st.cpu, st.cpu.pc + 4⟩, st.data) RETIRE_SUCCESS (⟨fin.cpu, fin.cpu.pc⟩, fin.data) := ⟨readByte st ⟨src, dst, immWord imm⟩, by simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, noStk, dec, Load.address, okR, guard], lbu_sail_correct h win st.cpu st.data 4 src dst imm inLo inHi⟩
theorem sb_matches_permissions (win : DataWindow cfg base size attrs) (hw : attrs.writable = true) (fetch : Fetch) (rd wr : Writable) (st : RV32Memory.Machine) (rs1 rs2 : Reg) (imm : BitVec 12) (noReg : fetchInst fetch st.cpu.pc = none) (dec : storeAt fetch st.cpu.pc = some ⟨rs1, rs2, immWord imm⟩) (okW : wr (st.cpu.read rs1 + immWord imm) = true) (inLo : base.toNat ≤ (st.cpu.read rs1 + immWord imm).toNat) (inHi : (st.cpu.read rs1 + immWord imm).toNat + 1 ≤ base.toNat + size.toNat) :
    ∃ fin, RV32Permissions.step fetch rd wr st = some fin ∧ DataExec cfg (stepClock (sailStore h imm (index rs2) (index rs1) 1)) (⟨st.cpu, st.cpu.pc + 4⟩, st.data) RETIRE_SUCCESS (⟨fin.cpu, fin.cpu.pc⟩, fin.data) := ⟨RV32Memory.write st ⟨rs1, rs2, immWord imm⟩, by simp [RV32Permissions.step, RV32Leaf.step, noReg, dec, Store.address, okW, guard], sb_sail_correct h win hw st.cpu st.data 4 rs1 rs2 imm inLo inHi⟩
theorem word_stack_matches_permissions (win : DataWindow cfg base size attrs) (saving : Bool) (hw : saving = true → attrs.writable = true) (fetch : Fetch) (rd wr : Writable) (st : RV32Memory.Machine) (rs1 reg : Reg) (imm : BitVec 12) (stride : UInt32) (noReg : fetchInst fetch st.cpu.pc = none) (noSt : storeAt fetch st.cpu.pc = none) (okPerm : wordAllowed (if saving then wr else rd) (st.cpu.read rs1 + immWord imm) = true) (inLo : base.toNat ≤ (st.cpu.read rs1 + immWord imm).toNat) (inHi : (st.cpu.read rs1 + immWord imm).toNat + 4 ≤ base.toNat + size.toNat) (hAlign : (st.cpu.read rs1 + immWord imm).toNat % 4 = 0)
    (hdec : (stride = 4 ∧ stackAt fetch st.cpu.pc = none ∧ loadAt fetch st.cpu.pc = none ∧ wordAt fetch st.cpu.pc = some ⟨saving, rs1, reg, immWord imm⟩) ∨ (stride = 2 ∧ rs1 = 2 ∧ stackAt fetch st.cpu.pc = some ⟨saving, reg, immWord imm⟩)) :
    ∃ fin, RV32Permissions.step fetch rd wr st = some fin ∧ DataExec cfg (stepClock (if saving then sailStore h imm (index reg) (index rs1) 4 else sailLoad h imm (index rs1) (index reg) false 4)) (⟨st.cpu, st.cpu.pc + stride⟩, st.data) RETIRE_SUCCESS (⟨fin.cpu, fin.cpu.pc⟩, fin.data) := by
  rcases hdec with ⟨rfl, noStk, noLd, dec⟩ | ⟨rfl, rfl, dec⟩ <;> cases saving
  · exact ⟨wordExec st ⟨false, rs1, reg, immWord imm⟩, by simp only [Bool.false_eq_true, ↓reduceIte] at okPerm; simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, noStk, noLd, dec, WordOp.address, okPerm, guard], lw_sail_correct h win st.cpu st.data 4 rs1 reg imm inLo inHi hAlign⟩
  · exact ⟨wordExec st ⟨true, rs1, reg, immWord imm⟩, by simp only [↓reduceIte] at okPerm; simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, noStk, noLd, dec, WordOp.address, okPerm, guard], sw_sail_correct h win (hw rfl) st.cpu st.data 4 rs1 reg imm inLo inHi hAlign⟩
  · exact ⟨stackExec st ⟨false, reg, immWord imm⟩, by simp only [Bool.false_eq_true, ↓reduceIte] at okPerm; simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, dec, StackOp.address, okPerm, guard], lw_sail_correct h win st.cpu st.data 2 2 reg imm inLo inHi hAlign⟩
  · exact ⟨stackExec st ⟨true, reg, immWord imm⟩, by simp only [↓reduceIte] at okPerm; simp [RV32Permissions.step, RV32Leaf.step, noReg, noSt, dec, StackOp.address, okPerm, guard], sw_sail_correct h win (hw rfl) st.cpu st.data 2 2 reg imm inLo inHi hAlign⟩
abbrev WriteFault (cfg : SysConfig) (addr : BitVec 34) (w : Nat) (exc : ExceptionType) (st : RV32Sail.Machine × Bytes) : Prop := DataExec cfg (dataMemWriteEA (.Physaddr addr) w .Machine (.Store .Data) .PBMT_PMA false false false) st (.Err (.Physaddr addr, exc)) st ∧ ∀ fin, ¬ DataExec cfg (dataMemWriteEA (.Physaddr addr) w .Machine (.Store .Data) .PBMT_PMA false false false) st (.Ok ()) fin
theorem store_denied_hit {rBase rSize : BitVec 64} {rAttrs : PMA} (addr : BitVec 34) (w : Nat) (hit : matching_pma_region cfg.pma (.Physaddr addr) w = some (pmaRegion rBase rSize rAttrs)) (hnw : rAttrs.writable = false)
    (e : Option ExceptionType) (hpmp : SysOnly cfg (Functions.StrictPmp.pmpCheck (.Physaddr addr) w (.Store .Data) .Machine) e) (he : e = none ∨ e = some (.E_SAMO_Access_Fault ())) (st : RV32Sail.Machine × Bytes) : WriteFault cfg addr w (.E_SAMO_Access_Fault ()) st := by
  have hp := pma_check_err (.Store .Data) addr w hit _ (.inl ⟨rfl, hnw, ⟨e, hpmp, he⟩, rfl⟩)
  have hs : SysOnly cfg (dataMemWriteEA (.Physaddr addr) w .Machine (.Store .Data) .PBMT_PMA false false false) (.Err (.Physaddr addr, .E_SAMO_Access_Fault ())) := by unfold dataMemWriteEA CtrlMem.memWriteEA; simp only [bind, bind_assoc]; exact sys_run_bind hp .done
  exact ⟨hs.toData st, fun _ hok => by cases (hs.unique hok).1⟩
theorem store_denied_fault (base size : BitVec 64) (attrs : PMA) (tail : List PMA_Region) (hpma : cfg.pma = pmaRegion base size attrs :: tail) (hlim : base.toNat + size.toNat < 2^64) (hnw : attrs.writable = false) (hpmp : cfg.pmpcfg[0]! = 0x99#8 ∨ cfg.pmpcfg[0]! = 0x9d#8)
    (addr : BitVec 34) (w : Nat) (ok : w = 1 ∨ w = 4) (inLo : base.toNat ≤ addr.toNat) (inHi : addr.toNat + w ≤ base.toNat + size.toNat) (pLo : Functions.StrictPmp.lower cfg.pmpaddr[0]! ≤ addr.toNat) (pHi : addr.toNat + w ≤ Functions.StrictPmp.upper cfg.pmpaddr[0]!) (st : RV32Sail.Machine × Bytes) : WriteFault cfg addr w (.E_SAMO_Access_Fault ()) st :=
  store_denied_hit addr w (hpma ▸ range_hit base size attrs tail addr w ok hlim inLo inHi) hnw _ (pmp_sys (.Store .Data) addr w ok pLo pHi _ (.inr ⟨hpmp, rfl, rfl⟩)) (.inr rfl) st
theorem store_denied_readonly_snapshot (addr : BitVec 34) (w : Nat) (ok : w = 1 ∨ w = 4) (inLo : 0x60000 ≤ addr.toNat) (inHi : addr.toNat + w ≤ 0x61000) (st : RV32Sail.Machine × Bytes) : WriteFault ⟨[roSnapshotWindow], Vector.replicate 64 0x99#8, Vector.replicate 64 0x181ff#32⟩ addr w (.E_SAMO_Access_Fault ()) st :=
  store_denied_fault (cfg := ⟨[roSnapshotWindow], Vector.replicate 64 0x99#8, Vector.replicate 64 0x181ff#32⟩) 0x60000#64 0x1000#64 (dataPma false) [] rfl (by decide) rfl (.inl rfl) addr w ok inLo inHi inLo inHi st
theorem store_denied_rx_code (addr : BitVec 34) (w : Nat) (ok : w = 1 ∨ w = 4) (inLo : 0x10000 ≤ addr.toNat) (inHi : addr.toNat + w ≤ 0x20000) (st : RV32Sail.Machine × Bytes) : WriteFault ⟨[rxCodeWindow], Vector.replicate 64 0x9d#8, Vector.replicate 64 0x5fff#32⟩ addr w (.E_SAMO_Access_Fault ()) st :=
  store_denied_fault (cfg := ⟨[rxCodeWindow], Vector.replicate 64 0x9d#8, Vector.replicate 64 0x5fff#32⟩) 0x10000#64 0x10000#64 (Functions.StrictPma.code true) [] rfl (by decide) rfl (.inr rfl) addr w ok inLo inHi inLo inHi st
theorem misaligned_lw_sw_fault (win : DataWindow cfg base size attrs) (hw : attrs.writable = true) (addr : BitVec 34) (inLo : base.toNat ≤ addr.toNat) (inHi : addr.toNat + 4 ≤ base.toNat + size.toNat) (hmis : addr.toNat % 4 ≠ 0) (st : RV32Sail.Machine × Bytes) :
    (DataExec cfg (dataMemRead h (.Load .Data) .PBMT_PMA .Machine (.Physaddr addr) 4 false false false) st (.Err (.Physaddr addr, .E_Load_Addr_Align ())) st ∧ ∀ v fin, ¬ DataExec cfg (dataMemRead h (.Load .Data) .PBMT_PMA .Machine (.Physaddr addr) 4 false false false) st (.Ok v) fin) ∧ WriteFault cfg addr 4 (.E_SAMO_Addr_Align ()) st := by
  obtain ⟨tail, hpma⟩ := win.pmaHead; have hit := hpma ▸ range_hit base size attrs tail addr 4 (.inr rfl) (by have := win.pmaBound; omega) inLo inHi
  have hpL := pma_check_err (.Load .Data) addr 4 hit _ (.inr ⟨.inl ⟨rfl, win.attrsOk.1, rfl⟩, win.attrsOk.2.1, win.attrsOk.2.2, hmis, pmp_sys (.Load .Data) addr 4 (.inr rfl) (by have := win.pmpRW; omega) (by have := win.pmpRW; omega) none (.inl ⟨win.pmpRW.1, .inl rfl, rfl⟩)⟩)
  have hpS := pma_check_err (.Store .Data) addr 4 hit _ (.inr ⟨.inr ⟨rfl, hw, rfl⟩, win.attrsOk.2.1, win.attrsOk.2.2, hmis, pmp_sys (.Store .Data) addr 4 (.inr rfl) (by have := win.pmpRW; omega) (by have := win.pmpRW; omega) none (.inl ⟨win.pmpRW.1, .inr rfl, rfl⟩)⟩)
  have hsL : SysOnly cfg (dataMemRead h (.Load .Data) .PBMT_PMA .Machine (.Physaddr addr) 4 false false false) (.Err (.Physaddr addr, .E_Load_Addr_Align ())) := by change SysOnly cfg (MemoryRead.plain h.devRead (.Load .Data) .PBMT_PMA .Machine (.Physaddr addr) 4) _; rw [MemoryRead.plain_eq]; unfold SingleChunk.checked Checked.prefixRead; simp only [bind, bind_assoc]; exact SysOnly.bind (sys_run_bind hpL .done) .done
  have hsS : SysOnly cfg (dataMemWriteEA (.Physaddr addr) 4 .Machine (.Store .Data) .PBMT_PMA false false false) (.Err (.Physaddr addr, .E_SAMO_Addr_Align ())) := by unfold dataMemWriteEA CtrlMem.memWriteEA; simp only [bind, bind_assoc]; exact sys_run_bind hpS .done
  exact ⟨⟨hsL.toData st, fun _ _ h => by cases (hsL.unique h).1⟩, ⟨hsS.toData st, fun _ h => by cases (hsS.unique h).1⟩⟩
end
end LeanNative.RV32Sail.DataMem
