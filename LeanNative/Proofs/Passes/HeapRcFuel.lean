import LeanNative.Proofs.Passes.HeapRenameOps

/-!
# Fuel of `heapRcDecAux` (`LeanNative.Proofs.Passes.HeapRcFuel`)

Fuel is consumed only when a cell is erased, so any successful run needs at most `cells.length`
fuel: `heapRcDecAux_fuel` shows a success with some fuel gives the same result with any fuel
`≥ h.cells.length`. `heapRcDecAux_length_le` shows decrements never grow the cell list.
These let a pass compare `heapRcDec` on heaps of different sizes (e.g. with a ghost cell).
-/

namespace LeanNative.Proofs.Passes.HeapRename

open LeanNative.IR
open LeanNative.Semantics

theorem filter_ne_length_lt {l : List (Addr × HeapObj)} {a : Addr} (hm : a ∈ l.map Prod.fst) :
    (l.filter (·.1 != a)).length < l.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
  exact ⟨c, hc, by simp⟩

theorem mem_keys_of_lookup {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) :
    a ∈ h.cells.map Prod.fst :=
  mem_keys_of_live (by simp [Heap.isLive, hl])

theorem eraseCell_length_lt {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) :
    (h.eraseCell a).cells.length < h.cells.length :=
  filter_ne_length_lt (mem_keys_of_lookup hl)

theorem writeCell_length_le {h : Heap} {a : Addr} {o o' : HeapObj} (hl : h.lookup? a = some o) :
    (h.writeCell a o').cells.length ≤ h.cells.length := by
  have := filter_ne_length_lt (mem_keys_of_lookup hl)
  simp only [Heap.writeCell, List.length_cons]
  omega

/-! ## Decrements never grow the heap -/

theorem heapRcDecList_length_le_of (f : Nat)
    (hA : ∀ {h h' : Heap} {v : Val} {n : Nat}, heapRcDecAux f h v n = some h' →
      h'.cells.length ≤ h.cells.length) :
    ∀ {vs : List Val} {h h' : Heap}, heapRcDecList f h vs = some h' →
      h'.cells.length ≤ h.cells.length
  | [], h, h', hL => by
    simp only [heapRcDecList, Option.some.injEq] at hL
    subst hL; exact Nat.le_refl _
  | v :: vs, h, h', hL => by
    simp only [heapRcDecList] at hL
    cases h1 : heapRcDecAux f h v 1 with
    | none => simp [h1] at hL
    | some h1' =>
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at hL
      exact Nat.le_trans (heapRcDecList_length_le_of f hA hL) (hA h1)

theorem heapRcDecAux_length_le_of (f : Nat)
    (hL : ∀ f', f = f' + 1 → ∀ {vs : List Val} {h h' : Heap}, heapRcDecList f' h vs = some h' →
      h'.cells.length ≤ h.cells.length)
    {h h' : Heap} {v : Val} {n : Nat} (hD : heapRcDecAux f h v n = some h') :
    h'.cells.length ≤ h.cells.length := by
  cases n with
  | zero =>
    simp only [heapRcDecAux] at hD
    split at hD
    · cases hD; exact Nat.le_refl _
    · cases hD
  | succ k =>
    cases v with
    | ptr a =>
      simp only [heapRcDecAux] at hD
      cases hl : h.lookup? a with
      | none => simp [hl] at hD
      | some o =>
        simp only [hl, Option.bind_eq_bind, Option.bind_some] at hD
        by_cases h1 : o.rc < k + 1
        · simp [h1] at hD
        · by_cases h2 : k + 1 < o.rc
          · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hD
            subst hD; exact writeCell_length_le hl
          · simp only [h1, h2, ↓reduceIte] at hD
            cases f with
            | zero => simp at hD
            | succ f' =>
              simp only at hD
              exact Nat.le_trans (hL f' rfl hD) (Nat.le_of_lt (eraseCell_length_lt hl))
    | word _ _ => simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD; exact Nat.le_refl _
    | imm _ => simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD; exact Nat.le_refl _
    | unit => simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD; exact Nat.le_refl _

theorem heapRcDecAux_length_le : ∀ (f : Nat) {h h' : Heap} {v : Val} {n : Nat},
    heapRcDecAux f h v n = some h' → h'.cells.length ≤ h.cells.length
  | 0, _, _, _, _, hD => heapRcDecAux_length_le_of 0 (fun _ e => absurd e (by omega)) hD
  | f + 1, _, _, _, _, hD => heapRcDecAux_length_le_of (f + 1) (fun f' e => by
      obtain rfl : f = f' := by omega
      exact heapRcDecList_length_le_of f (heapRcDecAux_length_le f)) hD

theorem heapRcDecList_length_le (f : Nat) {vs : List Val} {h h' : Heap}
    (hL : heapRcDecList f h vs = some h') : h'.cells.length ≤ h.cells.length :=
  heapRcDecList_length_le_of f (heapRcDecAux_length_le f) hL

/-! ## `cells.length` fuel suffices -/

theorem heapRcDecList_fuel_of (f : Nat)
    (hA : ∀ {h h' : Heap} {v : Val} {n : Nat}, heapRcDecAux f h v n = some h' →
      ∀ g, h.cells.length ≤ g → heapRcDecAux g h v n = some h') :
    ∀ {vs : List Val} {h h' : Heap}, heapRcDecList f h vs = some h' →
      ∀ g, h.cells.length ≤ g → heapRcDecList g h vs = some h'
  | [], h, h', hL, g, _ => by
    simp only [heapRcDecList] at hL ⊢; exact hL
  | v :: vs, h, h', hL, g, hg => by
    simp only [heapRcDecList] at hL ⊢
    cases h1 : heapRcDecAux f h v 1 with
    | none => simp [h1] at hL
    | some h1' =>
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at hL
      rw [hA h1 g hg]
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact heapRcDecList_fuel_of f hA hL g
        (Nat.le_trans (heapRcDecAux_length_le f h1) hg)

theorem heapRcDecAux_fuel_of (f : Nat)
    (hL : ∀ f', f = f' + 1 → ∀ {vs : List Val} {h h' : Heap}, heapRcDecList f' h vs = some h' →
      ∀ g, h.cells.length ≤ g → heapRcDecList g h vs = some h')
    {h h' : Heap} {v : Val} {n : Nat} (hD : heapRcDecAux f h v n = some h') :
    ∀ g, h.cells.length ≤ g → heapRcDecAux g h v n = some h' := by
  intro g hg
  cases n with
  | zero => simp only [heapRcDecAux] at hD ⊢; exact hD
  | succ k =>
    cases v with
    | ptr a =>
      simp only [heapRcDecAux] at hD ⊢
      cases hl : h.lookup? a with
      | none => simp [hl] at hD
      | some o =>
        simp only [hl, Option.bind_eq_bind, Option.bind_some] at hD ⊢
        by_cases h1 : o.rc < k + 1
        · simp [h1] at hD
        · by_cases h2 : k + 1 < o.rc
          · simp only [h1, h2, ↓reduceIte] at hD ⊢; exact hD
          · simp only [h1, h2, ↓reduceIte] at hD ⊢
            have hlt := eraseCell_length_lt hl
            cases f with
            | zero => simp at hD
            | succ f' =>
              obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
              simp only at hD ⊢
              exact hL f' rfl hD g' (by omega)
    | word _ _ => simp only [heapRcDecAux] at hD ⊢; exact hD
    | imm _ => simp only [heapRcDecAux] at hD ⊢; exact hD
    | unit => simp only [heapRcDecAux] at hD ⊢; exact hD

/-- A successful decrement with any fuel gives the same result with any fuel `≥ cells.length`. -/
theorem heapRcDecAux_fuel : ∀ (f : Nat) {h h' : Heap} {v : Val} {n : Nat},
    heapRcDecAux f h v n = some h' → ∀ g, h.cells.length ≤ g → heapRcDecAux g h v n = some h'
  | 0, _, _, _, _, hD => heapRcDecAux_fuel_of 0 (fun _ e => absurd e (by omega)) hD
  | f + 1, _, _, _, _, hD => heapRcDecAux_fuel_of (f + 1) (fun f' e => by
      obtain rfl : f = f' := by omega
      exact heapRcDecList_fuel_of f (heapRcDecAux_fuel f)) hD

theorem heapRcDecList_fuel (f : Nat) {vs : List Val} {h h' : Heap}
    (hL : heapRcDecList f h vs = some h') :
    ∀ g, h.cells.length ≤ g → heapRcDecList g h vs = some h' :=
  heapRcDecList_fuel_of f (heapRcDecAux_fuel f) hL

/-- Any successful `heapRcDecAux` run agrees with `heapRcDec`. -/
theorem heapRcDec_of_aux {f : Nat} {h h' : Heap} {v : Val} {n : Nat}
    (hD : heapRcDecAux f h v n = some h') : heapRcDec h v n = some h' :=
  heapRcDecAux_fuel f hD _ (Nat.le_refl _)

end LeanNative.Proofs.Passes.HeapRename
