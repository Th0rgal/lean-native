import PmaSlice

open Sail Sail.ArchSem
namespace LeanRV32D.Functions.StrictPma

abbrev Status := Result Phys_Mem_Access_Info ExceptionType

inductive ReadsRegions (regions : List PMA_Region) (result : Status) : SailM Status → Prop where
  | step {next : List PMA_Region → SailM Status} (done : next regions = FreeM.pure result) :
      ReadsRegions regions result (.impure (.inl (.ok (.regRead Register.pma_regions none))) next)

def fetch (addr : BitVec 34) (width : Nat) : SailM Status :=
  pmaCheck (.Physaddr addr) width (.InstructionFetch ()) .PBMT_PMA false

def grant : Status := .Ok ⟨.CannotSplit, 0⟩
def fault : Status := .Err (.E_Fetch_Access_Fault ())

theorem alignedMag (attrs : PMA) (addr : BitVec 34) (width : Nat) (aligned : addr.toNat % width = 0) :
    mag_pma_check attrs (.InstructionFetch ()) (.Physaddr addr) width = pure (.Ok (.CannotSplit, 0)) := by
  have align : is_aligned_paddr (.Physaddr addr) width = true := by
    unfold is_aligned_paddr
    have rem : Int.tmod (BitVec.toNatInt addr) width = 0 := by
      change Int.ofNat (addr.toNat % width) = 0
      rw [aligned]; rfl
    simp only [rem]
    rfl
  simp only [mag_pma_check, align]
  rfl

theorem permit (regions : List PMA_Region) (entry : PMA_Region) (addr : BitVec 34) (width : Nat)
    (hit : matching_pma_region regions (.Physaddr addr) width = some entry)
    (exec : entry.attributes.executable = true) (aligned : addr.toNat % width = 0) :
    ReadsRegions regions grant (fetch addr width) := by
  apply ReadsRegions.step
  cases entry
  dsimp only at exec
  simp only [FreeM.bind, PreSail.instMonadLiftPreSailMPreSailME.lift, pure, bind, hit,
    override_PMA, exec, alignedMag _ _ _ aligned]
  rfl

theorem deny (regions : List PMA_Region) (entry : PMA_Region) (addr : BitVec 34) (width : Nat)
    (hit : matching_pma_region regions (.Physaddr addr) width = some entry)
    (exec : entry.attributes.executable = false) : ReadsRegions regions fault (fetch addr width) := by
  apply ReadsRegions.step
  cases entry
  dsimp only at exec
  simp only [FreeM.bind, PreSail.instMonadLiftPreSailMPreSailME.lift, pure, bind, hit, override_PMA, exec]
  rfl

theorem miss (regions : List PMA_Region) (addr : BitVec 34) (width : Nat)
    (absent : matching_pma_region regions (.Physaddr addr) width = none) :
    ReadsRegions regions fault (fetch addr width) := by
  apply ReadsRegions.step
  simp only [FreeM.bind, PreSail.instMonadLiftPreSailMPreSailME.lift, pure, bind, absent]
  rfl

def segment (base size : BitVec 64) (attrs : PMA) : PMA_Region := ⟨base, size, attrs, false⟩
def page (attrs : PMA) : PMA_Region := segment 0x20000#64 0x1000#64 attrs
def signerSegment (attrs : PMA) : PMA_Region := segment 0x10000#64 0x10000#64 attrs

private theorem segmentSubset (segBase segSize base size : BitVec 64)
    (bound : segBase.toNat + segSize.toNat < 2^64)
    (low : segBase.toNat ≤ base.toNat) (high : base.toNat + size.toNat ≤ segBase.toNat + segSize.toNat) :
    range_subset base size segBase segSize = true := by
  have sum := BitVec.toNat_add_of_lt (x := base) (y := size) (Nat.lt_of_le_of_lt high bound)
  have segSum := BitVec.toNat_add_of_lt (x := segBase) (y := segSize) bound
  have segEnd : (segBase + segSize - segBase).toNat = segSize.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (segSum.symm ▸ Nat.le_add_right _ _)), segSum,
      Nat.add_sub_cancel_left]
  have start := BitVec.toNat_sub_of_le (x := base) (y := segBase) (BitVec.le_def.mpr low)
  have finish := BitVec.toNat_sub_of_le (x := base + size) (y := segBase)
    (BitVec.le_def.mpr (sum.symm ▸ Nat.le_trans low (Nat.le_add_right _ _)))
  have ordered := Nat.sub_le_sub_right (Nat.le_add_right base.toNat size.toNat) segBase.toNat
  have inside := Nat.sub_le_sub_right high segBase.toNat
  rw [Nat.add_sub_cancel_left] at inside
  have first := Nat.le_trans ordered inside
  unfold range_subset zopz0zIzJ_u
  simp only [BitVec.toNatInt, start, finish, sum, segEnd]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Int.ofNat_le.mpr first),
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Int.ofNat_le.mpr inside), decide_eq_true (Int.ofNat_le.mpr ordered)⟩⟩

theorem segmentHit (segBase segSize : BitVec 64) (attrs : PMA) (tail : List PMA_Region)
    (addr : BitVec 34) (width : Nat) (bound : segBase.toNat + segSize.toNat < 2^64)
    (size : width = 2 ∨ width = 4) (low : segBase.toNat ≤ addr.toNat)
    (high : addr.toNat + width ≤ segBase.toNat + segSize.toNat) :
    matching_pma_region (segment segBase segSize attrs :: tail) (.Physaddr addr) width =
      some (segment segBase segSize attrs) := by
  have base : (zero_extend (m := 64) addr).toNat = addr.toNat :=
    BitVec.toNat_setWidth_of_le (b := addr) (w' := 64) (by decide)
  have bytes : (to_bits (l := 64) width).toNat = width := by rcases size with rfl | rfl <;> rfl
  have fits := segmentSubset segBase segSize (zero_extend (m := 64) addr) (to_bits (l := 64) width)
    bound (by rw [base]; exact low) (by rw [base, bytes]; exact high)
  simp only [matching_pma_region, matching_pma_region_bits_range, bits_of_physaddr, segment, fits]
  rfl

theorem segmentPermit (segBase segSize : BitVec 64) (attrs : PMA) (tail : List PMA_Region)
    (addr : BitVec 34) (width : Nat) (bound : segBase.toNat + segSize.toNat < 2^64)
    (size : width = 2 ∨ width = 4) (low : segBase.toNat ≤ addr.toNat)
    (high : addr.toNat + width ≤ segBase.toNat + segSize.toNat)
    (exec : attrs.executable = true) (aligned : addr.toNat % width = 0) :
    ReadsRegions (segment segBase segSize attrs :: tail) grant (fetch addr width) :=
  permit _ _ _ _ (segmentHit segBase segSize attrs tail addr width bound size low high) exec aligned

theorem segmentDeny (segBase segSize : BitVec 64) (attrs : PMA) (tail : List PMA_Region)
    (addr : BitVec 34) (width : Nat) (bound : segBase.toNat + segSize.toNat < 2^64)
    (size : width = 2 ∨ width = 4) (low : segBase.toNat ≤ addr.toNat)
    (high : addr.toNat + width ≤ segBase.toNat + segSize.toNat) (exec : attrs.executable = false) :
    ReadsRegions (segment segBase segSize attrs :: tail) fault (fetch addr width) :=
  deny _ _ _ _ (segmentHit segBase segSize attrs tail addr width bound size low high) exec

theorem pageHit (attrs : PMA) (tail : List PMA_Region) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (low : 0x20000 ≤ addr.toNat) (high : addr.toNat + width ≤ 0x21000) :
    matching_pma_region (page attrs :: tail) (.Physaddr addr) width = some (page attrs) :=
  segmentHit 0x20000#64 0x1000#64 attrs tail addr width (by decide) size low high

theorem pagePermit (attrs : PMA) (tail : List PMA_Region) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (low : 0x20000 ≤ addr.toNat) (high : addr.toNat + width ≤ 0x21000)
    (exec : attrs.executable = true) (aligned : addr.toNat % width = 0) :
    ReadsRegions (page attrs :: tail) grant (fetch addr width) :=
  segmentPermit 0x20000#64 0x1000#64 attrs tail addr width (by decide) size low high exec aligned

theorem pageDeny (attrs : PMA) (tail : List PMA_Region) (addr : BitVec 34) (width : Nat)
    (size : width = 2 ∨ width = 4) (low : 0x20000 ≤ addr.toNat) (high : addr.toNat + width ≤ 0x21000)
    (exec : attrs.executable = false) : ReadsRegions (page attrs :: tail) fault (fetch addr width) :=
  segmentDeny 0x20000#64 0x1000#64 attrs tail addr width (by decide) size low high exec

def code (execute : Bool) : PMA where
  mem_type := .MainMemory
  cacheable := true
  coherent := true
  executable := execute
  readable := true
  writable := false
  read_idempotent := true
  write_idempotent := true
  misaligned_exceptions := ⟨some .AccessFault, some .AccessFault, .AccessFault, .AccessFault⟩
  atomic_support := .AMONone
  reservability := .RsrvNone
  supports_cbo_zero := false
  supports_pte_read := false
  supports_pte_write := false
  misaligned_atomicity_granule_size_exp := 0
  vector_misaligned_atomicity_granule_size_exp := 0

theorem linkedWord : ReadsRegions [page (code true)] grant (fetch 0x20020#34 4) :=
  pagePermit _ _ _ _ (.inr rfl) (by decide) (by decide) rfl (by decide)

theorem lastHalf : ReadsRegions [page (code true)] grant (fetch 0x20ffe#34 2) :=
  pagePermit _ _ _ _ (.inl rfl) (by decide) (by decide) rfl (by decide)

theorem noExec : ReadsRegions [page (code false)] fault (fetch 0x20020#34 4) :=
  pageDeny _ _ _ _ (.inr rfl) (by decide) (by decide) rfl

theorem crossing : ReadsRegions [page (code true)] fault (fetch 0x20ffe#34 4) :=
  miss _ _ _ (by rfl)

theorem misaligned : ∃ next : List PMA_Region → SailM Status,
    fetch 0x20002#34 4 = FreeM.impure (.inl (.ok (.regRead Register.pma_regions none))) next ∧
    ∃ abort, next [page (code true)] = FreeM.impure (.inl (.error (.User
      (.Error_internal_error "sys/pma.sail:206: PMA: Invalid misaligned instruction fetch.")))) abort := by
  exact ⟨_, rfl, _, rfl⟩

end LeanRV32D.Functions.StrictPma
