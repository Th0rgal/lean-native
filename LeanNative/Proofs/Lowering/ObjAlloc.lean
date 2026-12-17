import LeanNative.Proofs.Lowering.ObjDec

/-!
# Track B (object lowering 6/n): allocation with `φ` extension

The call and alloc cases of the obj simulation have to extend the address map `φ` with the fresh
cell. #182's `alloc_ctor` clause of `ShimOwn` is **too weak** for that:
- it does not bound the new region (`a + objSize < 2^63`);
- it does not place the region below `σ'.nextAlloc`.

Both are `HeapMem` conjuncts. A bump allocator near the top of the address space really does break the
bound (it would need `σ.nextAlloc + 16 + 8k < 2^63`). So `ShimAlloc` states the strengthened clause
under that **memory-not-exhausted** premise, and `rtOracle` satisfies it. `ShimOwn` is unchanged.

`heapMem_alloc_nil`: after a field-less `heapAlloc`, `HeapMem` holds for the new heap under the
extension `φ[h.nextAddr ↦ a]`. Here `PtrsBelow` (every live address, and every pointer field, is below
`nextAddr`) is the invariant that makes the extension sound. Without it, an old field pointing to the
not-yet-allocated `nextAddr` would change meaning. `PtrsBelow` is preserved by the allocation.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Proofs.Lowering.RcSplit

/-- **Strengthened `alloc_ctor` clause.** The new region is bounded and lies below `nextAlloc`,
given that memory is not exhausted. -/
def ShimAlloc (oracle : Oracle) : Prop :=
  ∀ φ h σ (tag k sz : BitVec 32), HeapMem φ h σ → tag.toNat < 2 ^ 8 →
    σ.nextAlloc + 16 + 8 * k.toNat < 2 ^ 63 →
    ∃ σ' a, oracle "lean_native_rt_alloc_ctor" [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] σ =
        some { dst := some (.ptr (BitVec.ofNat 64 a)), mem := σ' } ∧
      HeapMem φ h σ' ∧ a % 8 = 0 ∧ 0 < a ∧ a + (8 + 8 * k.toNat) < 2 ^ 63 ∧
      a + (8 + 8 * k.toNat) ≤ σ'.nextAlloc ∧
      (∀ b o, h.lookup? b = some o → rangesDisjoint (φ b) (objSize o) a (8 + 8 * k.toNat) = true) ∧
      ∃ mid, σ'.readBytesAt a 8 = bytes8 (hdrWord 1 k.toNat tag.toNat mid)

theorem rtOracle_shimAlloc : ShimAlloc rtOracle := by
  intro φ h σ tag k sz H _ hroom
  have hab : σ.nextAlloc < allocBase σ := by unfold allocBase; omega
  have hab' : allocBase σ ≤ σ.nextAlloc + 8 := by unfold allocBase; omega
  have hlen := bytes8_length (freshHeader σ k.toNat tag.toNat)
  have hnext : (allocMem σ k.toNat tag.toNat).nextAlloc = allocBase σ + 8 + 8 * k.toNat := by
    simp only [allocMem, writeBytesAt_nextAlloc]
  refine ⟨allocMem σ k.toNat tag.toNat, allocBase σ, by simp [rtOracle]; rfl, ?_, by unfold allocBase; omega,
    by unfold allocBase; omega, by omega, by omega, ?_, ?_⟩
  · apply heapMem_frame H
    · omega
    · intro q n hq
      show ((({ σ with nextAlloc := allocBase σ + 8 + 8 * k.toNat } : ByteMem).writeBytesAt
          (allocBase σ) (bytes8 (freshHeader σ k.toNat tag.toNat))).readBytesAt q n) = σ.readBytesAt q n
      rw [ByteMem.readBytesAt_writeBytesAt_disjoint _ _ _ _ _ (by
            rw [hlen]; unfold rangesDisjoint; simp; omega)]
      exact readBytesAt_cells σ { σ with nextAlloc := allocBase σ + 8 + 8 * k.toNat } rfl q n
  · intro b o hb
    have := H.2.2.2 b o hb
    unfold rangesDisjoint; simp; omega
  · refine ⟨blockMid σ (allocBase σ), ?_⟩
    simp only [allocMem]
    rw [← hlen, ByteMem.readBytesAt_writeBytesAt_same]
    rfl

/-- Every live address, and every pointer stored in a live cell, is below `nextAddr`. -/
def PtrsBelow (h : Heap) : Prop :=
  ∀ b o, h.lookup? b = some o → b < h.nextAddr ∧ ∀ c, Val.ptr c ∈ o.objs → c < h.nextAddr

/-- `φ` extended with the fresh address `n ↦ a`. -/
def extendφ (φ : AddrMap) (n a : Nat) : AddrMap := fun b => if b = n then a else φ b

theorem valBits_extend {φ : AddrMap} {n a : Nat} {v : Val} {p : BitVec 64}
    (hv : ∀ c, v = .ptr c → c < n) (h : ValBits φ v p) : ValBits (extendφ φ n a) v p := by
  cases v with
  | ptr c =>
    have hc := hv c rfl
    show p = BitVec.ofNat 64 (if c = n then a else φ c)
    rw [if_neg (Nat.ne_of_lt hc)]; exact h
  | imm _ => exact h
  | unit => exact h
  | word => exact h

theorem lookup_alloc (h : Heap) (cell : HeapObj) (hc : 1 ≤ cell.rc) (b : Addr) (ob : HeapObj) :
    ({ h.writeCell h.nextAddr cell with nextAddr := h.nextAddr + 1 } : Heap).lookup? b = some ob ↔
      (b = h.nextAddr ∧ ob = cell) ∨ (b ≠ h.nextAddr ∧ h.lookup? b = some ob) :=
  lookup_writeCell_iff h h.nextAddr b cell ob hc

theorem disj_comm {a s b t : Nat} (h : rangesDisjoint a s b t = true) : rangesDisjoint b t a s = true := by
  unfold rangesDisjoint at h ⊢; simp only [decide_eq_true_eq] at h ⊢; omega

/-- **Field-less allocation re-establishes `HeapMem` under `φ[h.nextAddr ↦ a]`**, given the facts
`ShimAlloc` provides for `k = 0`. It also preserves `PtrsBelow`. -/
theorem heapMem_alloc_nil {φ : AddrMap} {h h' : Heap} {σ' : ByteMem} {a tag : Nat}
    {scs : List (ScalarTy × BitVec 64)} {v : Val}
    (H : HeapMem φ h σ') (hP : PtrsBelow h) (h8 : a % 8 = 0) (hpos : 0 < a) (hlt : a + 8 < 2 ^ 63)
    (htag : tag < 2 ^ 8) (hna : a + 8 ≤ σ'.nextAlloc)
    (hdisj : ∀ b o, h.lookup? b = some o → rangesDisjoint (φ b) (objSize o) a 8 = true)
    (hrc : ∃ mid, σ'.readBytesAt a 8 = bytes8 (hdrWord 1 0 tag mid))
    (hal : heapAlloc h tag [] scs = some (v, h')) :
    v = .ptr h.nextAddr ∧ HeapMem (extendφ φ h.nextAddr a) h' σ' ∧ PtrsBelow h' ∧
      h'.nextAddr = h.nextAddr + 1 ∧ (∀ b, b < h.nextAddr → extendφ φ h.nextAddr a b = φ b) := by
  simp only [heapAlloc, List.all_nil, Bool.not_true, Bool.false_eq_true, ite_false, Option.some.injEq,
    Prod.mk.injEq] at hal
  obtain ⟨rfl, rfl⟩ := hal
  have hφn : extendφ φ h.nextAddr a h.nextAddr = a := by simp [extendφ]
  have hφo : ∀ b, b ≠ h.nextAddr → extendφ φ h.nextAddr a b = φ b := fun b hb => by simp [extendφ, hb]
  have hL := lookup_alloc h { rc := 1, tag := tag, objs := [], scalars := scs } (Nat.le_refl 1)
  obtain ⟨H1, H2, H3, H4⟩ := H
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_⟩, ?_, rfl, fun b hb => hφo b (Nat.ne_of_lt hb)⟩
  · intro b o hb
    rcases (hL b o).1 hb with ⟨rfl, rfl⟩ | ⟨hne, hb⟩
    · rw [hφn]
      refine ⟨h8, hpos, by simpa [objSize] using hlt, ?_, htag⟩
      show [].length < 256; decide
    · rw [hφo b hne]; exact H1 b o hb
  · intro b c ob oc hb hc hbc
    rcases (hL b ob).1 hb with ⟨rfl, rfl⟩ | ⟨hbn, hb⟩ <;>
      rcases (hL c oc).1 hc with ⟨rfl, rfl⟩ | ⟨hcn, hc⟩
    · exact absurd rfl hbc
    · rw [hφn, hφo c hcn]; exact disj_comm (by simpa [objSize] using hdisj c oc hc)
    · rw [hφn, hφo b hbn]; simpa [objSize] using hdisj b ob hb
    · rw [hφo b hbn, hφo c hcn]; exact H2 b c ob oc hb hc hbc
  · intro b o hb
    rcases (hL b o).1 hb with ⟨rfl, rfl⟩ | ⟨hne, hb⟩
    · rw [hφn]
      obtain ⟨mid, hr⟩ := hrc
      exact ⟨_, hr, hdrRc_hdrWord, hdrOther_hdrWord, hdrTag_hdrWord, fun i w hw => by simp at hw⟩
    · rw [hφo b hne]
      obtain ⟨w, R1, Rc, Ro, Rt, R3⟩ := H3 b o hb
      refine ⟨w, R1, Rc, Ro, Rt, fun i w hw => ?_⟩
      obtain ⟨p, hp, hr⟩ := R3 i w hw
      refine ⟨p, valBits_extend (fun c hc => ?_) hp, hr⟩
      subst hc
      exact (hP b o hb).2 c (List.mem_of_getElem? hw)
  · intro b o hb
    rcases (hL b o).1 hb with ⟨rfl, rfl⟩ | ⟨hne, hb⟩
    · rw [hφn]; simpa [objSize] using hna
    · rw [hφo b hne]; exact H4 b o hb
  · intro b o hb
    rcases (hL b o).1 hb with ⟨rfl, rfl⟩ | ⟨_, hb⟩
    · exact ⟨Nat.lt_succ_self _, fun c hc => by simp at hc⟩
    · obtain ⟨hb1, hb2⟩ := hP b o hb
      exact ⟨Nat.lt_succ_of_lt hb1, fun c hc => Nat.lt_succ_of_lt (hb2 c hc)⟩

/-- **Field-less `alloc_ctor` step with `φ` extension.** Under `ShimAlloc oracle`, the shim call
matches `heapAlloc h tag [] scs`. The result is related under an extension `φ'` of `φ` that agrees
with `φ` below `h.nextAddr`, and `HeapMem` and `PtrsBelow` are re-established. -/
theorem alloc_nil_step {oracle : Oracle} (hA : ShimAlloc oracle) {φ : AddrMap} {h h' : Heap} {σ : ByteMem}
    {tag : Nat} {scs : List (ScalarTy × BitVec 64)} {v : Val} (t sz : BitVec 32)
    (H : HeapMem φ h σ) (hP : PtrsBelow h) (hroom : σ.nextAlloc + 16 < 2 ^ 63)
    (ht : tag = t.toNat) (htag : tag < 2 ^ 8) (hal : heapAlloc h tag [] scs = some (v, h')) :
    ∃ σ' lv φ', oracle "lean_native_rt_alloc_ctor" [.bits .i32 t, .bits .i32 0#32, .bits .i32 sz] σ =
        some { dst := some lv, mem := σ' } ∧
      HeapMem φ' h' σ' ∧ PtrsBelow h' ∧ ValRel φ' v lv ∧ (∀ b, b < h.nextAddr → φ' b = φ b) := by
  have htn : t.toNat < 2 ^ 8 := by omega
  obtain ⟨σ', a, ho, H', h8, hpos, hlt, hna, hdisj, hrc⟩ :=
    hA φ h σ t 0#32 sz H (by simpa using htn) (by simpa using hroom)
  have ht0 : (0#32 : BitVec 32).toNat = 0 := rfl
  simp only [ht0, Nat.mul_zero, Nat.add_zero] at hlt hna hdisj hrc
  have hlt' : a + 8 < 2 ^ 63 := by simpa [objSize] using hlt
  obtain ⟨rfl, H'', hP', -, hag⟩ :=
    heapMem_alloc_nil (φ := φ) (h := h) (h' := h') (σ' := σ') (a := a) (tag := tag)
      (scs := scs) (v := v) H' hP h8 hpos hlt' htag hna hdisj (by rw [ht]; exact hrc) hal
  refine ⟨σ', _, extendφ φ h.nextAddr a, ho, H'', hP', ⟨_, ?_, rfl⟩, hag⟩
  show BitVec.ofNat 64 a = BitVec.ofNat 64 (if h.nextAddr = h.nextAddr then a else φ h.nextAddr)
  simp

end LeanNative.Proofs.Lowering.ObjRel
