import LeanNative.Proofs.Lowering.RcSplit
import LeanNative.Proofs.Passes.HeapRename

/-!
# Track B (object lowering 2/n): `rcDec x n` as `n` unit decrements

`LLVMLower` lowers `rcDec x n` on an object to `n` copies of `call lean_native_rt_dec(x)`, while
`OmniEval` performs one `heapRcDec h v n`, which erases a cell whose count reaches `0` and decrements
its children. This file proves the split, including the erase case:

* `heapRcDec_fuel_mono`: fuel monotonicity of `heapRcDecAux` / `heapRcDecList`;
* `heapRcDec_preserves`: a generic invariant principle (live-cell write / erase), instantiated to
  `heapRcDec_keeps_dead` and `heapRcDec_keeps_nodup`;
* `heapRcDec_split`, `heapRcDec_eq_decSteps`: one decrement by `n + 1` equals `n + 1` unit decrements.

The side condition `KeysNodup` (distinct cell addresses, Track A `HeapRename`) makes the erase
fuel `h.cells.length` coincide on both sides. An exhaustive search over every heap with at most 3
cells, addresses in {0, 1} (duplicates allowed), `rc ≤ 3` and children ⊆ {0, 1} found no
counterexample to the split *without* `KeysNodup`. The condition is a proof convenience, not a known
necessity.
-/

namespace LeanNative.Proofs.Lowering.RcSplit

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

theorem decAux_zero (fuel : Nat) (h : Heap) (v : Val) :
    heapRcDecAux fuel h v 0 = if valWellFormed h v then some h else none := by
  rw [heapRcDecAux]

theorem decAux_word (fuel : Nat) (h : Heap) (w b n) :
    heapRcDecAux fuel h (.word w b) (n + 1) = some h := by
  rw [heapRcDecAux]; omega

theorem decAux_imm (fuel : Nat) (h : Heap) (k n) :
    heapRcDecAux fuel h (.imm k) (n + 1) = some h := by
  rw [heapRcDecAux]; omega

theorem decAux_unit (fuel : Nat) (h : Heap) (n) :
    heapRcDecAux fuel h .unit (n + 1) = some h := by
  rw [heapRcDecAux]; omega

theorem decAux_ptr (fuel : Nat) (h : Heap) (a : Addr) (n : Nat) :
    heapRcDecAux fuel h (.ptr a) (n + 1) = (h.lookup? a).bind (fun o =>
      if o.rc < n + 1 then none
      else if n + 1 < o.rc then some (h.writeCell a { o with rc := o.rc - (n + 1) })
      else match fuel with
        | 0 => none
        | f' + 1 => heapRcDecList f' (h.eraseCell a) o.objs) := by
  rw [heapRcDecAux]
  · cases h.lookup? a <;> rfl
  · omega

theorem decList_nil (fuel : Nat) (h : Heap) : heapRcDecList fuel h [] = some h := by
  rw [heapRcDecList]

theorem decList_cons (fuel : Nat) (h : Heap) (v : Val) (vs : List Val) :
    heapRcDecList fuel h (v :: vs) = (heapRcDecAux fuel h v 1).bind (fun h1 => heapRcDecList fuel h1 vs) := by
  rw [heapRcDecList]; rfl

theorem decAuxMono_of {f g : Nat} (hfg : f ≤ g)
    (hL : ∀ f', f' + 1 = f → ∀ h vs r, heapRcDecList f' h vs = some r → heapRcDecList (g - 1) h vs = some r)
    (h : Heap) (v : Val) (n : Nat) (r : Heap) (H : heapRcDecAux f h v n = some r) :
    heapRcDecAux g h v n = some r := by
  cases n with
  | zero => rw [decAux_zero] at H ⊢; exact H
  | succ n =>
    cases v with
    | word w b => rw [decAux_word] at H ⊢; exact H
    | imm k => rw [decAux_imm] at H ⊢; exact H
    | unit => rw [decAux_unit] at H ⊢; exact H
    | ptr a =>
      rw [decAux_ptr] at H ⊢
      cases hl : h.lookup? a with
      | none => simp [hl] at H
      | some o =>
        simp only [hl, Option.bind_some] at H ⊢
        by_cases h1 : o.rc < n + 1
        · simp [h1] at H
        · by_cases h2 : n + 1 < o.rc
          · simpa [h1, h2] using H
          · simp only [h1, h2, ite_false] at H ⊢
            cases f with
            | zero => simp at H
            | succ f' =>
              obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
              exact hL f' rfl _ _ _ H

theorem decListMono_of {f g : Nat}
    (hA : ∀ h v n r, heapRcDecAux f h v n = some r → heapRcDecAux g h v n = some r) :
    ∀ (vs : List Val) (h r : Heap), heapRcDecList f h vs = some r → heapRcDecList g h vs = some r := by
  intro vs
  induction vs with
  | nil => intro h r H; rw [decList_nil] at H ⊢; exact H
  | cons v vs ih =>
    intro h r H
    rw [decList_cons] at H ⊢
    cases hx : heapRcDecAux f h v 1 with
    | none => simp [hx] at H
    | some h1 =>
      simp only [hx, Option.bind_some] at H
      rw [hA _ _ _ _ hx, Option.bind_some]
      exact ih _ _ H

/-- Fuel monotonicity of `heapRcDecAux` / `heapRcDecList`: a successful run is preserved by more fuel. -/
theorem heapRcDec_fuel_mono (f : Nat) : ∀ g, f ≤ g →
    (∀ h v n r, heapRcDecAux f h v n = some r → heapRcDecAux g h v n = some r) ∧
    (∀ vs h r, heapRcDecList f h vs = some r → heapRcDecList g h vs = some r) := by
  induction f with
  | zero =>
    intro g hg
    have hA := decAuxMono_of hg (fun f' hf' => absurd hf' (by omega))
    exact ⟨hA, decListMono_of hA⟩
  | succ f ih =>
    intro g hg
    have hA := decAuxMono_of hg (fun f' hf' => by
      cases hf'
      exact fun h vs r => (ih (g - 1) (by omega)).2 vs h r)
    exact ⟨hA, decListMono_of hA⟩

/-- Any heap property preserved by writing a live cell and by erasing a live cell is preserved by
`heapRcDecAux` / `heapRcDecList`. -/
theorem heapRcDec_preserves (P : Heap → Prop)
    (hw : ∀ h b o o', h.lookup? b = some o → P h → P (h.writeCell b o'))
    (he : ∀ h b o, h.lookup? b = some o → P h → P (h.eraseCell b)) (f : Nat) :
    (∀ h v n r, heapRcDecAux f h v n = some r → P h → P r) ∧
    (∀ vs h r, heapRcDecList f h vs = some r → P h → P r) := by
  have hL : ∀ f, (∀ h v n r, heapRcDecAux f h v n = some r → P h → P r) →
      ∀ vs h r, heapRcDecList f h vs = some r → P h → P r := by
    intro f hA vs
    induction vs with
    | nil => intro h r H hp; rw [decList_nil] at H; cases H; exact hp
    | cons v vs ih =>
      intro h r H hp
      rw [decList_cons] at H
      cases hx : heapRcDecAux f h v 1 with
      | none => simp [hx] at H
      | some h1 => simp only [hx, Option.bind_some] at H; exact ih _ _ H (hA _ _ _ _ hx hp)
  induction f with
  | zero =>
    have hA : ∀ h v n r, heapRcDecAux 0 h v n = some r → P h → P r := by
      intro h v n r H hp
      cases n with
      | zero => rw [decAux_zero] at H; split at H <;> simp_all
      | succ n =>
        cases v with
        | word => rw [decAux_word] at H; cases H; exact hp
        | imm => rw [decAux_imm] at H; cases H; exact hp
        | unit => rw [decAux_unit] at H; cases H; exact hp
        | ptr a =>
          rw [decAux_ptr] at H
          cases hl : h.lookup? a with
          | none => simp [hl] at H
          | some o =>
            simp only [hl, Option.bind_some] at H
            split at H
            · simp at H
            · split at H
              · cases H; exact hw _ _ _ _ hl hp
              · simp at H
    exact ⟨hA, hL 0 hA⟩
  | succ f ih =>
    have hA : ∀ h v n r, heapRcDecAux (f + 1) h v n = some r → P h → P r := by
      intro h v n r H hp
      cases n with
      | zero => rw [decAux_zero] at H; split at H <;> simp_all
      | succ n =>
        cases v with
        | word => rw [decAux_word] at H; cases H; exact hp
        | imm => rw [decAux_imm] at H; cases H; exact hp
        | unit => rw [decAux_unit] at H; cases H; exact hp
        | ptr a =>
          rw [decAux_ptr] at H
          cases hl : h.lookup? a with
          | none => simp [hl] at H
          | some o =>
            simp only [hl, Option.bind_some] at H
            split at H
            · simp at H
            · split at H
              · cases H; exact hw _ _ _ _ hl hp
              · exact ih.2 _ _ _ H (he _ _ _ hl hp)
    exact ⟨hA, hL (f + 1) hA⟩

theorem lookup_rc {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) : 1 ≤ o.rc := by
  unfold Heap.lookup? at hl
  split at hl
  · split at hl
    · cases hl; assumption
    · simp at hl
  · simp at hl

theorem lookup_mem {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) :
    a ∈ h.cells.map Prod.fst := by
  unfold Heap.lookup? at hl
  split at hl
  · rename_i c heq
    have hm := List.mem_of_find?_eq_some heq
    have hc := List.find?_some heq
    simp only [beq_iff_eq] at hc
    exact List.mem_map.2 ⟨_, hm, hc⟩
  · simp at hl

theorem eraseCell_writeCell (h : Heap) (a : Addr) (o : HeapObj) :
    (h.writeCell a o).eraseCell a = h.eraseCell a := by
  simp [Heap.writeCell, Heap.eraseCell, List.filter_filter, List.filter_cons]

theorem lookup_eraseCell_self (h : Heap) (a : Addr) : (h.eraseCell a).lookup? a = none := by
  unfold Heap.lookup? Heap.eraseCell
  rw [List.find?_eq_none.2]
  intro x hx
  simp only [List.mem_filter, bne_iff_ne, ne_eq] at hx
  simpa using hx.2

theorem find?_filter_of {α} (p q : α → Bool) (hpq : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter q).find? p = l.find? p := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hp : p x = true
    · simp [List.filter_cons, hpq x hp, hp]
    · by_cases hq : q x = true
      · simp [List.filter_cons, hq, hp, ih]
      · simp [List.filter_cons, hq, hp, ih]

theorem lookup_ne_of {h : Heap} {a b : Addr} {o : HeapObj} (hb : h.lookup? b = some o)
    (ha : h.lookup? a = none) : b ≠ a := by
  intro e; subst e; simp [hb] at ha

theorem lookup_writeCell_ne (h : Heap) (a b : Addr) (o : HeapObj) (hne : b ≠ a) :
    (h.writeCell b o).lookup? a = h.lookup? a := by
  unfold Heap.lookup? Heap.writeCell
  simp only [List.find?_cons]
  have hb : (b == a) = false := by simpa using hne
  simp only [hb]
  rw [find?_filter_of (fun c : Addr × HeapObj => c.1 == a) (fun c => c.1 != b) (by
    intro x hx; simp only [beq_iff_eq] at hx; simp [hx, Ne.symm hne]) h.cells]

theorem lookup_eraseCell_ne (h : Heap) (a b : Addr) (hne : b ≠ a) :
    (h.eraseCell b).lookup? a = h.lookup? a := by
  unfold Heap.lookup? Heap.eraseCell
  dsimp only
  rw [find?_filter_of (fun c : Addr × HeapObj => c.1 == a) (fun c => c.1 != b) (by
    intro x hx; simp only [beq_iff_eq] at hx; simp [hx, Ne.symm hne]) h.cells]

/-- A dead (or absent) address stays dead through any `heapRcDecAux` / `heapRcDecList` run. -/
theorem heapRcDec_keeps_dead (a : Addr) (f : Nat) :
    (∀ h v n r, heapRcDecAux f h v n = some r → h.lookup? a = none → r.lookup? a = none) ∧
    (∀ vs h r, heapRcDecList f h vs = some r → h.lookup? a = none → r.lookup? a = none) :=
  heapRcDec_preserves (fun h => h.lookup? a = none)
    (fun h b o o' hb ha => by rw [lookup_writeCell_ne _ _ _ _ (lookup_ne_of hb ha)]; exact ha)
    (fun h b o hb ha => by rw [lookup_eraseCell_ne _ _ _ (lookup_ne_of hb ha)]; exact ha) f

open LeanNative.Proofs.Passes.HeapRename in
/-- Distinct cell addresses (`KeysNodup`, Track A) are preserved by every decrement run. -/
theorem heapRcDec_keeps_nodup (f : Nat) :
    (∀ h v n r, heapRcDecAux f h v n = some r → KeysNodup h → KeysNodup r) ∧
    (∀ vs h r, heapRcDecList f h vs = some r → KeysNodup h → KeysNodup r) :=
  heapRcDec_preserves KeysNodup
    (fun h b o o' _ hk => by
      unfold KeysNodup at hk ⊢
      simp only [Heap.writeCell, List.map_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp [List.mem_map, List.mem_filter]
      · exact (List.filter_sublist.map Prod.fst).nodup hk)
    (fun h b o _ hk => by
      unfold KeysNodup at hk ⊢
      exact (List.filter_sublist.map Prod.fst).nodup hk) f

theorem length_filter_key (a : Addr) : ∀ l : List (Addr × HeapObj), (l.map Prod.fst).Nodup →
    a ∈ l.map Prod.fst → (l.filter (fun c => c.1 != a)).length + 1 = l.length := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons x l ih =>
    intro hn hm
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases hx : x.1 = a
    · have hall : l.filter (fun c => c.1 != a) = l := by
        rw [List.filter_eq_self]
        intro c hc
        have : c.1 ≠ a := by
          intro e; apply hn.1; rw [hx, ← e]; exact List.mem_map_of_mem hc
        simpa using this
      simp [List.filter_cons, hx, hall]
    · have hm' : a ∈ l.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hm
        rcases hm with e | e
        · exact absurd e.symm hx
        · exact e
      have := ih hn.2 hm'
      simp [List.filter_cons, hx, this]

open LeanNative.Proofs.Passes.HeapRename in
theorem length_writeCell_live {h : Heap} {a : Addr} {o : HeapObj} (hk : KeysNodup h)
    (hl : h.lookup? a = some o) (o' : HeapObj) : (h.writeCell a o').cells.length = h.cells.length := by
  simp only [Heap.writeCell, List.length_cons]
  exact length_filter_key a h.cells hk (lookup_mem hl)

open LeanNative.Proofs.Passes.HeapRename in
/-- **One decrement by `n + 2` is a unit decrement followed by a decrement by `n + 1`**, including
the case where the count reaches `0` and the cell is erased (its children then decremented).
Side condition: distinct cell addresses (`KeysNodup`), which keeps the erase fuel `h.cells.length`
equal on both sides. -/
theorem heapRcDec_split (h : Heap) (v : Val) (n : Nat) (hk : KeysNodup h) :
    heapRcDec h v (n + 2) = (heapRcDec h v 1).bind (fun h1 => heapRcDec h1 v (n + 1)) := by
  unfold heapRcDec
  cases v with
  | word w b => simp only [decAux_word, Option.bind_some]
  | imm k => simp only [decAux_imm, Option.bind_some]
  | unit => simp only [decAux_unit, Option.bind_some]
  | ptr a =>
    simp only [decAux_ptr]
    cases hl : h.lookup? a with
    | none => simp
    | some o =>
      have hr := lookup_rc hl
      simp only [Option.bind_some]
      have hlen : 0 < h.cells.length := by
        have := lookup_mem hl
        cases hc : h.cells with
        | nil => simp [hc] at this
        | cons _ _ => simp
      obtain ⟨F, hF⟩ : ∃ F, h.cells.length = F + 1 := ⟨h.cells.length - 1, by omega⟩
      by_cases hlt : o.rc < n + 2
      · simp only [hlt, ite_true]
        by_cases h1 : 1 < o.rc
        · have hw := lookup_writeCell h a { o with rc := o.rc - 1 } (by simp; omega)
          simp only [show ¬ o.rc < 1 by omega, h1, ite_false, ite_true, Option.bind_some, decAux_ptr, hw]
          simp [show o.rc - 1 < n + 1 by omega]
        · have he : o.rc = 1 := by omega
          simp only [show ¬ o.rc < 1 by omega, show ¬ 1 < o.rc by omega, ite_false, hF]
          cases hd : heapRcDecList F (h.eraseCell a) o.objs with
          | none => rfl
          | some h1 =>
            have hdead := (heapRcDec_keeps_dead a F).2 _ _ _ hd (lookup_eraseCell_self h a)
            simp [decAux_ptr, hdead]
      · simp only [hlt, ite_false]
        by_cases hgt : n + 2 < o.rc
        · have hw := lookup_writeCell h a { o with rc := o.rc - 1 } (by simp; omega)
          simp only [hgt, ite_true, show ¬ o.rc < 1 by omega, show 1 < o.rc by omega, Nat.zero_add,
            ite_false, Option.bind_some, hw]
          simp only [show ¬ o.rc - 1 < n + 1 by omega, show n + 1 < o.rc - 1 by omega, ite_false, ite_true,
            writeCell_writeCell, show o.rc - 1 - (n + 1) = o.rc - (n + 1 + 1) by omega]
        · have he : o.rc = n + 2 := by omega
          have hw := lookup_writeCell h a { o with rc := o.rc - 1 } (by simp; omega)
          simp only [hgt, ite_false, show ¬ o.rc < 1 by omega, show 1 < o.rc by omega, ite_true,
            Option.bind_some, decAux_ptr, hw, length_writeCell_live hk hl, hF]
          simp only [show ¬ o.rc - 1 < n + 1 by omega, show ¬ n + 1 < o.rc - 1 by omega, ite_false,
            eraseCell_writeCell]

/-- `k` unit decrements of `v`, the heap effect of `k` lowered `lean_native_rt_dec` calls. -/
def decSteps (v : Val) : Nat → Heap → Option Heap
  | 0, h => some h
  | k + 1, h => (heapRcDec h v 1).bind (decSteps v k)

open LeanNative.Proofs.Passes.HeapRename in
/-- **`OmniEval`'s single `heapRcDec h v (n + 1)` equals `n + 1` unit decrements**, given distinct
cell addresses. -/
theorem heapRcDec_eq_decSteps (v : Val) (n : Nat) (h : Heap) (hk : KeysNodup h) :
    heapRcDec h v (n + 1) = decSteps v (n + 1) h := by
  induction n generalizing h with
  | zero =>
    simp only [decSteps]
    cases heapRcDec h v 1 <;> rfl
  | succ n ih =>
    rw [heapRcDec_split h v n hk]
    simp only [decSteps] at ih ⊢
    cases hd : heapRcDec h v 1 with
    | none => rfl
    | some h1 =>
      simp only [Option.bind_some]
      exact ih h1 ((heapRcDec_keeps_nodup _).1 _ _ _ _ hd hk)

end LeanNative.Proofs.Lowering.RcSplit
