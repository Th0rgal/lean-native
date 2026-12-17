import LeanNative.Proofs.Lowering.ObjRel

/-!
# Track B (object lowering 4/n): the freeing `dec` and full non-vacuity of `ShimOwn`

`memDecAux` / `memDecList` (in `ObjRel.lean`) is a byte-level model of `lean_native_rt_dec`. On
`rc = 1` it reads the cell's field words first and then decrements each one. Here it is shown to
match `heapRcDecAux` / `heapRcDecList` fuel for fuel (`memDec_sim`). That gives the full `dec` clause
(`rtOracle_dec`) and `rtOracle_shimOwn : ShimOwn rtOracle`.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Proofs.Lowering.RcSplit

/-- The word of an object value (the `ValBits` witness; `word` scalars get an arbitrary word). -/
def valWord (φ : AddrMap) : Val → BitVec 64
  | .ptr a => BitVec.ofNat 64 (φ a)
  | .imm n => BitVec.ofNat 64 (2 * n + 1)
  | .unit => 1#64
  | .word _ b => b

theorem valBits_eq {φ : AddrMap} {v : Val} {p : BitVec 64} (h : ValBits φ v p) :
    p = valWord φ v ∧ ValBits φ v (valWord φ v) := by
  cases v with
  | ptr a => exact ⟨h, rfl⟩
  | imm n => exact ⟨h.1, rfl, h.2⟩
  | unit => exact ⟨h, rfl⟩
  | word => exact absurd h id

theorem lookup_erase_some {h : Heap} {a b : Addr} {o : HeapObj}
    (hb : (h.eraseCell a).lookup? b = some o) : h.lookup? b = some o ∧ b ≠ a := by
  by_cases e : b = a
  · subst e; rw [lookup_eraseCell_self] at hb; cases hb
  · rw [lookup_eraseCell_ne _ _ _ (Ne.symm e)] at hb; exact ⟨hb, e⟩

theorem heapMem_erase {φ : AddrMap} {h : Heap} {σ : ByteMem} (a : Addr) (H : HeapMem φ h σ) :
    HeapMem φ (h.eraseCell a) σ := by
  obtain ⟨H1, H2, H3, H4⟩ := H
  refine ⟨fun b o hb => H1 b o (lookup_erase_some hb).1,
    fun b c ob oc hb hc hne => H2 b c ob oc (lookup_erase_some hb).1 (lookup_erase_some hc).1 hne,
    fun b o hb => H3 b o (lookup_erase_some hb).1, fun b o hb => H4 b o (lookup_erase_some hb).1⟩

theorem rcBound_erase {h : Heap} (a : Addr) (H : RcBound h) : RcBound (h.eraseCell a) :=
  fun b o hb => H b o (lookup_erase_some hb).1

theorem rcBound_setRc {h : Heap} {a : Addr} {o : HeapObj} (k : Nat) (H : RcBound h) (hk1 : 1 ≤ k)
    (hk : k < 2 ^ 32) : RcBound (h.writeCell a { o with rc := k }) := by
  intro b ob hb
  rcases (lookup_writeCell_iff h a b { o with rc := k } ob hk1).1 hb with ⟨_, rfl⟩ | ⟨_, hb⟩
  · exact hk
  · exact H b ob hb

/-- The field words of a live cell read back as `objs.map valWord`. -/
theorem readWords_objs {φ : AddrMap} {h : Heap} {σ : ByteMem} {a : Addr} {o : HeapObj}
    (H : HeapMem φ h σ) (hl : h.lookup? a = some o) :
    ∀ k j, j + k = o.objs.length →
      readWords σ (φ a + 8 + 8 * j) k = some ((o.objs.drop j).map (valWord φ)) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    simp [readWords, show o.objs.drop j = [] from List.drop_eq_nil_of_le (by omega)]
  | succ k ih =>
    intro j hj
    have hjl : j < o.objs.length := by omega
    obtain ⟨p, hp, hr⟩ := heapMem_field H hl (List.getElem?_eq_getElem hjl)
    have hpe := (valBits_eq hp).1
    have hnext := ih (j + 1) (by omega)
    rw [show φ a + 8 + 8 * (j + 1) = φ a + 8 + 8 * j + 8 by omega] at hnext
    rw [List.drop_eq_getElem_cons hjl]
    simp only [readWords, hr, decode8_bytes8, hnext, List.map_cons, hpe]

theorem children_valid {φ : AddrMap} {h : Heap} {σ : ByteMem} {a : Addr} {o : HeapObj}
    (H : HeapMem φ h σ) (hl : h.lookup? a = some o) : ∀ v ∈ o.objs, ValBits φ v (valWord φ v) := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨p, hp, -⟩ := heapMem_field H hl (List.getElem?_eq_getElem hi)
  exact (valBits_eq hp).2

/-- Every live cell of `h'` is live in `h` with the same number of fields, so its region is unchanged. -/
def RegSub (h' h : Heap) : Prop :=
  ∀ b o', h'.lookup? b = some o' → ∃ o, h.lookup? b = some o ∧ o'.objs.length = o.objs.length

theorem outside_mono {φ : AddrMap} {h h' : Heap} {x n : Nat} (ho : Outside φ h x n) (hs : RegSub h' h) :
    Outside φ h' x n := by
  intro b o' hb
  obtain ⟨o, hl, e⟩ := hs b o' hb
  have := ho b o hl
  unfold objSize at this ⊢
  rw [e]; exact this

theorem read_write_rc_outside {φ : AddrMap} {h : Heap} {σ : ByteMem} {a : Addr} {o : HeapObj}
    (hl : h.lookup? a = some o) {x n : Nat} (ho : Outside φ h x n) (w : BitVec 64) :
    (σ.writeBytesAt (φ a) (bytes8 w)).readBytesAt x n = σ.readBytesAt x n :=
  ByteMem.readBytesAt_writeBytesAt_disjoint _ _ _ _ _ (by
    rw [bytes8_length]
    exact disj_sub (ho a o hl) (Nat.le_refl _) (by unfold objSize; omega) (Nat.le_refl _) (Nat.le_refl _))

/-- Lockstep statement for one decrement. -/
def AuxSim (φ : AddrMap) (f g : Nat) : Prop :=
  ∀ h σ v h', HeapMem φ h σ → RcBound h → ValBits φ v (valWord φ v) → heapRcDecAux f h v 1 = some h' →
    ∃ σ', memDecAux g σ (valWord φ v) = some σ' ∧ HeapMem φ h' σ' ∧ RcBound h' ∧ RegSub h' h ∧
      ∀ x n, Outside φ h x n → σ'.readBytesAt x n = σ.readBytesAt x n

/-- Lockstep statement for a list of decrements. -/
def ListSim (φ : AddrMap) (f g : Nat) : Prop :=
  ∀ vs h σ h', HeapMem φ h σ → RcBound h → (∀ v ∈ vs, ValBits φ v (valWord φ v)) →
    heapRcDecList f h vs = some h' →
    ∃ σ', memDecList g σ (vs.map (valWord φ)) = some σ' ∧ HeapMem φ h' σ' ∧ RcBound h' ∧ RegSub h' h ∧
      ∀ x n, Outside φ h x n → σ'.readBytesAt x n = σ.readBytesAt x n

theorem listSim_of {φ : AddrMap} {f g : Nat} (hA : AuxSim φ f g) : ListSim φ f g := by
  intro vs
  induction vs with
  | nil =>
    intro h σ h' H hb _ hd
    rw [decList_nil] at hd; cases hd
    exact ⟨σ, memDecList_nil _ _, H, hb, fun b o hb => ⟨o, hb, rfl⟩, fun _ _ _ => rfl⟩
  | cons v vs ih =>
    intro h σ h' H hb hv hd
    rw [decList_cons] at hd
    cases hx : heapRcDecAux f h v 1 with
    | none => simp [hx] at hd
    | some h1 =>
      simp only [hx, Option.bind_some] at hd
      obtain ⟨σ1, hσ1, H1, hb1, hs1, hf1⟩ := hA h σ v h1 H hb (hv v (by simp)) hx
      obtain ⟨σ2, hσ2, H2, hb2, hs2, hf2⟩ := ih h1 σ1 h' H1 hb1 (fun w hw => hv w (by simp [hw])) hd
      have hs : RegSub h' h := by
        intro b o' hb'
        obtain ⟨o1, h1', e1⟩ := hs2 b o' hb'
        obtain ⟨o, h0, e0⟩ := hs1 b o1 h1'
        exact ⟨o, h0, e1.trans e0⟩
      refine ⟨σ2, ?_, H2, hb2, hs, fun x n ho => (hf2 x n (outside_mono ho hs1)).trans (hf1 x n ho)⟩
      rw [List.map_cons, memDecList_cons, hσ1, Option.bind_some]
      exact hσ2

theorem auxSim_of {φ : AddrMap} {f g : Nat} (hfg : f ≤ g)
    (hL : ∀ f', f' + 1 = f → ListSim φ f' (g - 1)) : AuxSim φ f g := by
  intro h σ v h' H hb hv hd
  cases v with
  | word => exact absurd hv id
  | imm n =>
    have hd0 := decAux_imm f h n 0
    simp only [Nat.zero_add] at hd0
    rw [hd0] at hd; cases hd
    have ht : (BitVec.ofNat 64 (2 * n + 1)).toNat = 2 * n + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hv.2
    exact ⟨σ, memDecAux_odd _ _ _ (by simp only [valWord, ht]; omega), H, hb,
      fun b o hb => ⟨o, hb, rfl⟩, fun _ _ _ => rfl⟩
  | unit =>
    have hd0 := decAux_unit f h 0
    simp only [Nat.zero_add] at hd0
    rw [hd0] at hd; cases hd
    exact ⟨σ, memDecAux_odd _ _ _ (by simp [valWord]), H, hb, fun b o hb => ⟨o, hb, rfl⟩, fun _ _ _ => rfl⟩
  | ptr a =>
    have hd0 := decAux_ptr f h a 0
    simp only [Nat.zero_add] at hd0
    rw [hd0] at hd
    cases hl : h.lookup? a with
    | none => simp [hl] at hd
    | some o =>
      simp only [hl, Option.bind_some] at hd
      have hr1 := lookup_rc hl
      have hrb := hb a o hl
      obtain ⟨ht, he, hlen, htag⟩ := toNat_ptr_bounds H hl
      obtain ⟨w, hwr, hrcw, how, htw⟩ := heapMem_hdr H hl
      have hrtw : hdrRc w = o.rc := by
        rw [hrcw]; exact Nat.mod_eq_of_lt hrb
      have hdec : decode8 (σ.readBytesAt (BitVec.ofNat 64 (φ a)).toNat 8) = some w := by
        rw [ht, hwr, decode8_bytes8]
      by_cases h1 : 1 < o.rc
      · simp only [show ¬ o.rc < 1 by omega, h1, ite_false, ite_true] at hd
        cases hd
        have hs : RegSub (h.writeCell a { o with rc := o.rc - 1 }) h := by
          intro b ob hb'
          rcases (lookup_writeCell_iff h a b _ ob (by show 1 ≤ o.rc - 1; omega)).1 hb' with ⟨rfl, rfl⟩ | ⟨_, hb'⟩
          · exact ⟨o, hl, rfl⟩
          · exact ⟨ob, hb', rfl⟩
        have how' : hdrOther w = o.objs.length := by
          rw [how, Nat.mod_eq_of_lt hlen]
        have htw' : hdrTag w = o.tag := by
          rw [htw, Nat.mod_eq_of_lt htag]
        have hword_eq : hdrWord (hdrRc w - 1) (hdrOther w) (hdrTag w) (hdrMid w) =
            hdrWord (o.rc - 1) o.objs.length o.tag (hdrMid w) := by
          rw [hrtw, how', htw']
        refine ⟨σ.writeBytesAt (φ a) (bytes8 (hdrWord (o.rc - 1) o.objs.length o.tag (hdrMid w))), ?_,
          heapMem_setRc _ _ H hl (by omega), rcBound_setRc _ hb (by omega) (by omega), hs,
          fun x n ho => read_write_rc_outside hl ho _⟩
        simp only [valWord]
        rw [memDecAux_shared g σ _ w (by rw [ht]; exact he) hdec (by rw [hrtw]; exact h1), ht, hword_eq]
      · have he1 : o.rc = 1 := by omega
        simp only [show ¬ o.rc < 1 by omega, h1, ite_false] at hd
        cases f with
        | zero => simp at hd
        | succ f' =>
          obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
          simp only at hd
          have hb1 := (H.1 a o hl).2.2
          unfold objSize at hb1
          have hws := readWords_objs H hl o.objs.length 0 (by omega)
          simp only [Nat.mul_zero, Nat.add_zero, List.drop_zero] at hws
          have how' : hdrOther w = o.objs.length := by
            rw [how, Nat.mod_eq_of_lt hlen]
          have hws' : readWords σ ((BitVec.ofNat 64 (φ a)).toNat + 8) (hdrOther w) =
              some (o.objs.map (valWord φ)) := by
            rw [ht, how']; exact hws
          obtain ⟨σ', h1', H', hb', hs', hf'⟩ := hL f' rfl o.objs (h.eraseCell a) σ h' (heapMem_erase a H)
            (rcBound_erase a hb) (children_valid H hl) hd
          have hs : RegSub h' h := by
            intro b o' hb''
            obtain ⟨o1, h1'', e⟩ := hs' b o' hb''
            exact ⟨o1, (lookup_erase_some h1'').1, e⟩
          refine ⟨σ', ?_, H', hb', hs,
            fun x n ho => hf' x n (fun b ob hb'' => ho b ob (lookup_erase_some hb'').1)⟩
          simp only [valWord]
          rw [memDecAux_free g' σ _ w (o.objs.map (valWord φ)) (by rw [ht]; exact he) hdec
            (by rw [hrtw]; exact he1) hws']
          exact h1'

/-- **Lockstep simulation**: `memDecAux` / `memDecList` with at least the heap fuel implement
`heapRcDecAux` / `heapRcDecList`, preserving `HeapMem` and `RcBound`. -/
theorem memDec_sim (φ : AddrMap) (f : Nat) : ∀ g, f ≤ g → AuxSim φ f g ∧ ListSim φ f g := by
  induction f with
  | zero =>
    intro g hg
    have hA : AuxSim φ 0 g := auxSim_of hg (fun f' hf' => absurd hf' (by omega))
    exact ⟨hA, listSim_of hA⟩
  | succ f ih =>
    intro g hg
    have hA : AuxSim φ (f + 1) g := auxSim_of hg (fun f' hf' => by
      cases hf'
      exact (ih (g - 1) (by omega)).2)
    exact ⟨hA, listSim_of hA⟩

/-- **`rtOracle` satisfies the full `dec` clause of `ShimOwn`**, including freeing a cell and the
recursive child decrements. -/
theorem rtOracle_dec : ∀ φ h σ v lv h', HeapMem φ h σ → RcBound h → h.cells.length ≤ decFuel →
    ValRel φ v lv → heapRcDec h v 1 = some h' →
    ∃ σ', rtOracle "lean_native_rt_dec" [lv] σ = some { dst := none, mem := σ' } ∧ HeapMem φ h' σ' := by
  intro φ h σ v lv h' H hb hfuel hv hd
  obtain ⟨p, hp, rfl⟩ := hv
  obtain ⟨rfl, hv⟩ := valBits_eq hp
  obtain ⟨σ', hσ', H', -⟩ := (memDec_sim φ h.cells.length decFuel hfuel).1 h σ v h' H hb hv hd
  exact ⟨σ', by rw [rtOracle_dec_eq, hσ']; rfl, H'⟩

/-- `rtOracle`'s `dec` leaves every byte outside the live object regions of `h` unchanged. -/
theorem rtOracle_dec_frame : ∀ φ h σ v lv h' r, HeapMem φ h σ → RcBound h → h.cells.length ≤ decFuel →
    ValRel φ v lv → heapRcDec h v 1 = some h' → rtOracle "lean_native_rt_dec" [lv] σ = some r →
    ∀ x n, Outside φ h x n → r.mem.readBytesAt x n = σ.readBytesAt x n := by
  intro φ h σ v lv h' r H hb hfuel hv hd hr x n ho
  obtain ⟨p, hp, rfl⟩ := hv
  obtain ⟨rfl, hv⟩ := valBits_eq hp
  obtain ⟨σ', hσ', -, -, -, hf⟩ := (memDec_sim φ h.cells.length decFuel hfuel).1 h σ v h' H hb hv hd
  rw [rtOracle_dec_eq, hσ'] at hr
  cases hr
  exact hf x n ho

/-- `rtOracle`'s `inc` leaves every byte outside the live object regions of `h` unchanged. -/
theorem rtOracle_inc_frame : ∀ φ h σ v lv h' r, HeapMem φ h σ → ValRel φ v lv → heapRcInc h v 1 = some h' →
    rtOracle "lean_native_rt_inc" [lv] σ = some r →
    ∀ x n, Outside φ h x n → r.mem.readBytesAt x n = σ.readBytesAt x n := by
  intro φ h σ v lv h' r H hv hi hr x n ho
  obtain ⟨p, hp, rfl⟩ := hv
  cases v with
  | word => exact absurd hp id
  | imm k =>
    obtain ⟨rfl, hbd⟩ := hp
    have : (BitVec.ofNat 64 (2 * k + 1)).toNat = 2 * k + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hbd
    simp only [rtOracle, this] at hr; simp at hr; subst hr; rfl
  | unit =>
    subst hp
    simp [rtOracle] at hr; subst hr; rfl
  | ptr a =>
    subst hp
    obtain ⟨o, hl, -⟩ := heapRcInc_ptr_one hi
    obtain ⟨ht, he, hlen, htag⟩ := toNat_ptr_bounds H hl
    obtain ⟨w, hwr, -⟩ := heapMem_hdr H hl
    simp only [rtOracle, ht, he, hwr, decode8_bytes8] at hr
    simp at hr; subst hr
    exact read_write_rc_outside hl ho _

/-- `rtOracle`'s `alloc_ctor` leaves every byte below `nextAlloc` unchanged. -/
theorem rtOracle_alloc_frame : ∀ (φ : AddrMap) h σ (tag k sz : BitVec 32) r, HeapMem φ h σ →
    rtOracle "lean_native_rt_alloc_ctor" [.bits .i32 tag, .bits .i32 k, .bits .i32 sz] σ = some r →
    ∀ x n, x + n ≤ σ.nextAlloc → r.mem.readBytesAt x n = σ.readBytesAt x n := by
  intro φ h σ tag k sz r _ hr x n hx
  have hab : σ.nextAlloc < allocBase σ := by unfold allocBase; omega
  simp [rtOracle] at hr; subst hr
  show ((({ σ with nextAlloc := allocBase σ + 8 + 8 * k.toNat } : ByteMem).writeBytesAt
      (allocBase σ) (bytes8 (freshHeader σ k.toNat tag.toNat))).readBytesAt x n) = σ.readBytesAt x n
  rw [ByteMem.readBytesAt_writeBytesAt_disjoint _ _ _ _ _ (by
        rw [bytes8_length]; unfold rangesDisjoint; simp; omega)]
  exact readBytesAt_cells σ { σ with nextAlloc := allocBase σ + 8 + 8 * k.toNat } rfl x n

/-- **`ShimOwn` is non-vacuous**: the concrete oracle `rtOracle` satisfies every clause. -/
theorem rtOracle_shimOwn : ShimOwn rtOracle :=
  ⟨rtOracle_inc, rtOracle_dec, rtOracle_alloc, rtOracle_box, rtOracle_unbox,
    rtOracle_inc_frame, rtOracle_dec_frame, rtOracle_alloc_frame⟩

end LeanNative.Proofs.Lowering.ObjRel
