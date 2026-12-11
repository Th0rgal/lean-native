import LeanNative.Proofs.Passes.HeapRcFuel
import LeanNative.Proofs.Passes.HeapRenameRc

/-!
# RC faithfulness of the heap (`LeanNative.Proofs.Passes.OwnHeap`)

`RcInv h T`: every live cell's count covers the references to it from other cells plus the
tokens in `T` (a list of owned values, with repetition):
`pc a T + refs h a ≤ rcOf h a`.

The hardest lemma of the ownership plan is that a decrement that spends tokens it owns keeps the
invariant, through the whole cascade of frees (`heapRcDec_rcInv`).
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename

/-- Number of `.ptr a` in a list of values. -/
def pc (a : Addr) : List Val → Nat
  | [] => 0
  | .ptr b :: vs => (if b = a then 1 else 0) + pc a vs
  | .word _ _ :: vs | .imm _ :: vs | .unit :: vs => pc a vs

/-- References to `a` from a list of cells. -/
def refsL (a : Addr) : List (Addr × HeapObj) → Nat
  | [] => 0
  | (_, o) :: r => pc a o.objs + refsL a r

def refs (h : Heap) (a : Addr) : Nat := refsL a h.cells

def rcOf (h : Heap) (a : Addr) : Nat :=
  match h.lookup? a with
  | some o => o.rc
  | none => 0

/-- **RC faithfulness.** -/
def RcInv (h : Heap) (T : List Val) : Prop :=
  CellsPos h ∧ KeysNodup h ∧ ∀ a, pc a T + refs h a ≤ rcOf h a

/-! ## Counting -/

theorem pc_append (a : Addr) : ∀ (T U : List Val), pc a (T ++ U) = pc a T + pc a U
  | [], _ => by simp [pc]
  | .ptr b :: T, U => by simp only [List.cons_append, pc, pc_append a T U]; omega
  | .word _ _ :: T, U => by simp only [List.cons_append, pc, pc_append a T U]
  | .imm _ :: T, U => by simp only [List.cons_append, pc, pc_append a T U]
  | .unit :: T, U => by simp only [List.cons_append, pc, pc_append a T U]

theorem pc_replicate (a : Addr) (v : Val) : ∀ n, pc a (List.replicate n v) = if v = .ptr a then n else 0
  | 0 => by simp [pc]
  | n + 1 => by
    rw [List.replicate_succ]
    cases v with
    | ptr b =>
      simp only [pc, pc_replicate a (.ptr b) n, Val.ptr.injEq]
      by_cases e : b = a <;> simp [e]; omega
    | word _ _ => simp [pc, pc_replicate a _ n]
    | imm _ => simp [pc, pc_replicate a _ n]
    | unit => simp [pc, pc_replicate a _ n]

theorem rcInv_sub {h : Heap} {T U : List Val} (hI : RcInv h T) (hs : ∀ a, pc a U ≤ pc a T) :
    RcInv h U :=
  ⟨hI.1, hI.2.1, fun a => Nat.le_trans (Nat.add_le_add_right (hs a) _) (hI.2.2 a)⟩

theorem rcInv_append_left {h : Heap} {T U : List Val} (hI : RcInv h (T ++ U)) : RcInv h U :=
  rcInv_sub hI (fun a => by rw [pc_append]; omega)

/-! ## Cells -/

theorem refsL_split (c a : Addr) : ∀ (l : List (Addr × HeapObj)) (o : HeapObj),
    (l.map Prod.fst).Nodup → (∃ k, l.find? (·.1 == a) = some (k, o)) →
    refsL c l = pc c o.objs + refsL c (l.filter (·.1 != a))
  | [], _, _, ⟨_, hf⟩ => by simp at hf
  | (k, o') :: r, o, hn, ⟨k', hf⟩ => by
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases hk : k = a
    · subst hk
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨-, rfl⟩ := hf
      have hr : r.filter (·.1 != k) = r := by
        rw [List.filter_eq_self]; intro e he
        have : e.1 ≠ k := fun e' => hn.1 (e' ▸ List.mem_map_of_mem he)
        simpa using this
      simp [refsL, hr]
    · have hk' : (k == a) = false := by simpa using hk
      simp only [List.find?_cons, hk'] at hf
      have ih := refsL_split c a r o hn.2 ⟨k', hf⟩
      have hne : (k != a) = true := by simpa using hk
      simp only [refsL, List.filter_cons, hne, ↓reduceIte, ih]
      omega

theorem find_of_lookup {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) :
    ∃ k, h.cells.find? (·.1 == a) = some (k, o) := by
  unfold Heap.lookup? at hl
  cases hf : h.cells.find? (·.1 == a) with
  | none => rw [hf] at hl; cases hl
  | some e =>
    rw [hf] at hl
    obtain ⟨k, o'⟩ := e
    simp only at hl
    split at hl
    · cases hl; exact ⟨k, rfl⟩
    · cases hl

theorem refs_erase {h : Heap} (hn : KeysNodup h) {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o)
    (c : Addr) : refs h c = pc c o.objs + refs (h.eraseCell a) c :=
  refsL_split c a h.cells o hn (find_of_lookup hl)

theorem refs_write {h : Heap} (hn : KeysNodup h) {a : Addr} {o o' : HeapObj} (hl : h.lookup? a = some o)
    (he : o'.objs = o.objs) (c : Addr) : refs (h.writeCell a o') c = refs h c := by
  rw [refs_erase hn hl c]
  simp only [refs, Heap.writeCell, Heap.eraseCell, refsL, he]

theorem rcOf_write_self (h : Heap) (a : Addr) {o : HeapObj} (ho : 1 ≤ o.rc) :
    rcOf (h.writeCell a o) a = o.rc := by
  simp [rcOf, lookup_writeCell_self h a o ho]

theorem rcOf_write_ne (h : Heap) {a c : Addr} (o : HeapObj) (hc : a ≠ c) :
    rcOf (h.writeCell a o) c = rcOf h c := by
  simp [rcOf, lookup_writeCell_ne h o hc]

theorem rcOf_erase_self (h : Heap) (a : Addr) : rcOf (h.eraseCell a) a = 0 := by
  simp [rcOf, lookup_eraseCell_self]

theorem rcOf_erase_ne (h : Heap) {a c : Addr} (hc : a ≠ c) : rcOf (h.eraseCell a) c = rcOf h c := by
  simp [rcOf, lookup_eraseCell_ne h hc]

theorem rcOf_lookup {h : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o) : rcOf h a = o.rc := by
  simp [rcOf, hl]

/-! ## The hardest lemma: decrements keep RC faithfulness -/

theorem heapRcDecList_rcInv_of (f : Nat)
    (hA : ∀ {h h' : Heap} {v : Val} {n : Nat} {T : List Val}, RcInv h (List.replicate n v ++ T) →
      heapRcDecAux f h v n = some h' → RcInv h' T) :
    ∀ {vs : List Val} {h h' : Heap} {T : List Val}, RcInv h (vs ++ T) →
      heapRcDecList f h vs = some h' → RcInv h' T
  | [], h, h', T, hI, hL => by
    simp only [heapRcDecList, Option.some.injEq] at hL
    subst hL; simpa using hI
  | v :: vs, h, h', T, hI, hL => by
    simp only [heapRcDecList] at hL
    cases h1 : heapRcDecAux f h v 1 with
    | none => simp [h1] at hL
    | some h1' =>
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at hL
      exact heapRcDecList_rcInv_of f hA (hA (T := vs ++ T) (by simpa using hI) h1) hL

theorem heapRcDecAux_rcInv_of (f : Nat)
    (hL : ∀ f', f = f' + 1 → ∀ {vs : List Val} {h h' : Heap} {T : List Val}, RcInv h (vs ++ T) →
      heapRcDecList f' h vs = some h' → RcInv h' T)
    {h h' : Heap} {v : Val} {n : Nat} {T : List Val} (hI : RcInv h (List.replicate n v ++ T))
    (hD : heapRcDecAux f h v n = some h') : RcInv h' T := by
  cases n with
  | zero =>
    simp only [heapRcDecAux] at hD
    split at hD
    · cases hD; simpa using hI
    · cases hD
  | succ k =>
    cases v with
    | ptr a =>
      simp only [heapRcDecAux] at hD
      cases hl : h.lookup? a with
      | none => simp [hl] at hD
      | some o =>
        simp only [hl, Option.bind_eq_bind, Option.bind_some] at hD
        obtain ⟨hP, hN, hC⟩ := hI
        have hCa := hC a
        rw [pc_append, pc_replicate, rcOf_lookup hl] at hCa
        simp only [↓reduceIte] at hCa
        by_cases h1 : o.rc < k + 1
        · simp [h1] at hD
        · by_cases h2 : k + 1 < o.rc
          · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hD
            subst hD
            refine ⟨cellsPos_writeCell hP a (by simp; omega), keysNodup_writeCell hN a _, fun c => ?_⟩
            rw [refs_write (o' := { o with rc := o.rc - (k + 1) }) hN hl rfl c]
            by_cases hc : a = c
            · subst hc; rw [rcOf_write_self _ _ (by simp; omega)]; simp; omega
            · rw [rcOf_write_ne _ _ hc]
              have := hC c
              rw [pc_append, pc_replicate] at this
              simp only [Val.ptr.injEq, hc, ↓reduceIte] at this
              omega
          · simp only [h1, h2, ↓reduceIte] at hD
            cases f with
            | zero => simp at hD
            | succ f' =>
              simp only at hD
              refine hL f' rfl ⟨cellsPos_eraseCell hP a, keysNodup_eraseCell hN a, fun c => ?_⟩ hD
              have hr := refs_erase hN hl c
              rw [pc_append]
              by_cases hc : a = c
              · subst hc
                rw [rcOf_erase_self]
                omega
              · rw [rcOf_erase_ne _ hc]
                have := hC c
                rw [pc_append, pc_replicate] at this
                simp only [Val.ptr.injEq, hc, ↓reduceIte] at this
                omega
    | word _ _ =>
      simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD
      exact rcInv_append_left hI
    | imm _ =>
      simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD
      exact rcInv_append_left hI
    | unit =>
      simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD
      exact rcInv_append_left hI

theorem heapRcDecAux_rcInv : ∀ (f : Nat) {h h' : Heap} {v : Val} {n : Nat} {T : List Val},
    RcInv h (List.replicate n v ++ T) → heapRcDecAux f h v n = some h' → RcInv h' T
  | 0, _, _, _, _, _, hI, hD => heapRcDecAux_rcInv_of 0 (fun _ e => absurd e (by omega)) hI hD
  | f + 1, _, _, _, _, _, hI, hD => heapRcDecAux_rcInv_of (f + 1) (fun f' e => by
      obtain rfl : f = f' := by omega
      exact heapRcDecList_rcInv_of f (heapRcDecAux_rcInv f)) hI hD

/-- **Hardest lemma (RC part).** Spending `n` owned tokens of `v` keeps RC faithfulness for the
    remaining tokens, through every cascaded free. -/
theorem heapRcDec_rcInv {h h' : Heap} {v : Val} {n : Nat} {T : List Val}
    (hI : RcInv h (List.replicate n v ++ T)) (hD : heapRcDec h v n = some h') : RcInv h' T :=
  heapRcDecAux_rcInv _ hI hD

/-! ## Reachability from tokens -/

/-- `a` is reachable from the tokens `T` in at most `k` heap steps. -/
def reachN : Nat → List Val → Heap → Addr → Prop
  | 0, T, _, a => 0 < pc a T
  | k + 1, T, h, a => reachN k T h a ∨ ∃ c o, h.lookup? c = some o ∧ Val.ptr a ∈ o.objs ∧ reachN k T h c

def Reach (T : List Val) (h : Heap) (a : Addr) : Prop := ∃ k, reachN k T h a

/-- The cell at `c` is live in both heaps with the same contents (its count may differ). -/
def SameCell (h h' : Heap) (c : Addr) : Prop :=
  ∃ o o', h.lookup? c = some o ∧ h'.lookup? c = some o' ∧ o'.objs = o.objs ∧ o'.tag = o.tag ∧
    o'.scalars = o.scalars

/-- Every cell reachable from `T` survives unchanged. -/
def Pres (T : List Val) (h h' : Heap) : Prop := ∀ c, Reach T h c → SameCell h h' c

theorem pc_pos_of_mem {a : Addr} : ∀ {l : List Val}, Val.ptr a ∈ l → 0 < pc a l
  | .ptr b :: l, hm => by
    rcases List.mem_cons.mp hm with e | hm
    · cases e; simp [pc]; omega
    · have := pc_pos_of_mem hm; simp only [pc]; omega
  | .word _ _ :: l, hm => by
    rcases List.mem_cons.mp hm with e | hm
    · cases e
    · show 0 < pc a l; exact pc_pos_of_mem hm
  | .imm _ :: l, hm => by
    rcases List.mem_cons.mp hm with e | hm
    · cases e
    · show 0 < pc a l; exact pc_pos_of_mem hm
  | .unit :: l, hm => by
    rcases List.mem_cons.mp hm with e | hm
    · cases e
    · show 0 < pc a l; exact pc_pos_of_mem hm

theorem refs_pos_of_cell {h : Heap} (hn : KeysNodup h) {c a : Addr} {o : HeapObj}
    (hl : h.lookup? c = some o) (hm : Val.ptr a ∈ o.objs) : 0 < refs h a := by
  rw [refs_erase hn hl a]; have := pc_pos_of_mem hm; omega

theorem reachN_mono {T U : List Val} (hs : ∀ a, 0 < pc a T → 0 < pc a U) {h : Heap} :
    ∀ k {a : Addr}, reachN k T h a → reachN k U h a
  | 0, _, hr => hs _ hr
  | k + 1, _, hr => by
    rcases hr with hr | ⟨c, o, hl, hm, hr⟩
    · exact .inl (reachN_mono hs k hr)
    · exact .inr ⟨c, o, hl, hm, reachN_mono hs k hr⟩

theorem reach_mono {T U : List Val} (hs : ∀ a, 0 < pc a T → 0 < pc a U) {h : Heap} {a : Addr}
    (hr : Reach T h a) : Reach U h a :=
  let ⟨k, hk⟩ := hr; ⟨k, reachN_mono hs k hk⟩

theorem sub_append_left (T U : List Val) : ∀ a, 0 < pc a T → 0 < pc a (U ++ T) := by
  intro a h; rw [pc_append]; omega

/-- Reachable cells are live and counted. -/
theorem reachN_live {h : Heap} {T : List Val} (hI : RcInv h T) :
    ∀ k {a : Addr}, reachN k T h a → 0 < rcOf h a
  | 0, a, hk => Nat.lt_of_lt_of_le hk (by have := hI.2.2 a; omega)
  | k + 1, a, hk => by
    rcases hk with hk | ⟨c, o, hl, hm, -⟩
    · exact reachN_live hI k hk
    · have := refs_pos_of_cell hI.2.1 hl hm; have := hI.2.2 a; omega

theorem reach_live {h : Heap} {T : List Val} (hI : RcInv h T) {a : Addr} (hr : Reach T h a) :
    ∃ o, h.lookup? a = some o := by
  obtain ⟨k, hk⟩ := hr
  have hpos := reachN_live hI k hk
  unfold rcOf at hpos
  cases hl : h.lookup? a with
  | none => rw [hl] at hpos; cases hpos
  | some o => exact ⟨o, rfl⟩

/-- **Last link.** A cell whose count is exactly the `m` tokens being spent is unreachable from
    the remaining tokens. -/
theorem not_reach_of_exact {h : Heap} {a : Addr} {m : Nat} {T : List Val}
    (hI : RcInv h (List.replicate m (.ptr a) ++ T)) (hrc : rcOf h a = m) : ¬ Reach T h a := by
  have hC := hI.2.2 a
  rw [pc_append, pc_replicate, hrc] at hC
  simp only [↓reduceIte] at hC
  rintro ⟨k, hk⟩
  induction k with
  | zero => change 0 < pc a T at hk; omega
  | succ j ih =>
    rcases hk with hk | ⟨c, o, hl, hm, -⟩
    · exact ih hk
    · have := refs_pos_of_cell hI.2.1 hl hm; omega

/-- Chains survive when every reachable cell does. -/
theorem reachN_transport {T S : List Val} {h h' : Heap} (hP : Pres T h h')
    (hs : ∀ a, 0 < pc a S → 0 < pc a T) : ∀ k {a : Addr}, reachN k S h a → reachN k S h' a
  | 0, _, hr => hr
  | k + 1, a, hr => by
    rcases hr with hr | ⟨c, o, hl, hm, hr⟩
    · exact .inl (reachN_transport hP hs k hr)
    · obtain ⟨o1, o', hl1, hl', he, -⟩ := hP c ⟨k, reachN_mono hs k hr⟩
      rw [hl] at hl1; cases hl1
      exact .inr ⟨c, o', hl', he ▸ hm, reachN_transport hP hs k hr⟩

theorem reach_transport {T S : List Val} {h h' : Heap} (hP : Pres T h h')
    (hs : ∀ a, 0 < pc a S → 0 < pc a T) {a : Addr} (hr : Reach S h a) : Reach S h' a :=
  let ⟨k, hk⟩ := hr; ⟨k, reachN_transport hP hs k hk⟩

theorem sameCell_trans {h1 h2 h3 : Heap} {c : Addr} (h12 : SameCell h1 h2 c) (h23 : SameCell h2 h3 c) :
    SameCell h1 h3 c := by
  obtain ⟨o1, o2, l1, l2, e1, e2, e3⟩ := h12
  obtain ⟨o2', o3, l2', l3, f1, f2, f3⟩ := h23
  rw [l2] at l2'; cases l2'
  exact ⟨o1, o3, l1, l3, f1.trans e1, f2.trans e2, f3.trans e3⟩

theorem pres_trans {T U : List Val} {h1 h2 h3 : Heap} (h12 : Pres U h1 h2) (h23 : Pres T h2 h3)
    (hs : ∀ a, 0 < pc a T → 0 < pc a U) : Pres T h1 h3 := fun c hc =>
  sameCell_trans (h12 c (reach_mono hs hc)) (h23 c (reach_transport h12 hs hc))

theorem pres_refl {h : Heap} {T : List Val} (hI : RcInv h T) : Pres T h h := fun c hc => by
  obtain ⟨o, ho⟩ := reach_live hI hc
  exact ⟨o, o, ho, ho, rfl, rfl, rfl⟩

/-! ## The hardest lemma, reachability part -/

theorem heapRcDecList_pres_of (f : Nat)
    (hA : ∀ {h h' : Heap} {v : Val} {n : Nat} {T : List Val}, RcInv h (List.replicate n v ++ T) →
      heapRcDecAux f h v n = some h' → Pres T h h') :
    ∀ {vs : List Val} {h h' : Heap} {T : List Val}, RcInv h (vs ++ T) →
      heapRcDecList f h vs = some h' → Pres T h h'
  | [], h, h', T, hI, hL => by
    simp only [heapRcDecList, Option.some.injEq] at hL
    subst hL; exact pres_refl (by simpa using hI)
  | v :: vs, h, h', T, hI, hL => by
    simp only [heapRcDecList] at hL
    cases h1 : heapRcDecAux f h v 1 with
    | none => simp [h1] at hL
    | some h1' =>
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at hL
      have hI' : RcInv h (List.replicate 1 v ++ (vs ++ T)) := by simpa using hI
      exact pres_trans (hA hI' h1)
        (heapRcDecList_pres_of f hA (heapRcDecAux_rcInv f hI' h1) hL) (sub_append_left T vs)

theorem heapRcDecAux_pres_of (f : Nat)
    (hL : ∀ f', f = f' + 1 → ∀ {vs : List Val} {h h' : Heap} {T : List Val}, RcInv h (vs ++ T) →
      heapRcDecList f' h vs = some h' → Pres T h h')
    {h h' : Heap} {v : Val} {n : Nat} {T : List Val} (hI : RcInv h (List.replicate n v ++ T))
    (hD : heapRcDecAux f h v n = some h') : Pres T h h' := by
  have hI0 : RcInv h T := rcInv_append_left hI
  cases n with
  | zero =>
    simp only [heapRcDecAux] at hD
    split at hD
    · cases hD; exact pres_refl hI0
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
            subst hD
            intro c hc
            obtain ⟨oc, hoc⟩ := reach_live hI0 hc
            by_cases e : a = c
            · subst e; rw [hl] at hoc; cases hoc
              exact ⟨o, _, hl, lookup_writeCell_self h a _ (by simp; omega), rfl, rfl, rfl⟩
            · exact ⟨oc, oc, hoc, by rw [lookup_writeCell_ne h _ e]; exact hoc, rfl, rfl, rfl⟩
          · simp only [h1, h2, ↓reduceIte] at hD
            cases f with
            | zero => simp at hD
            | succ f' =>
              simp only at hD
              have hrc : rcOf h a = k + 1 := by rw [rcOf_lookup hl]; omega
              have hna := not_reach_of_exact hI hrc
              have hP1 : Pres T h (h.eraseCell a) := fun c hc => by
                have e : a ≠ c := fun e => hna (e ▸ hc)
                obtain ⟨oc, hoc⟩ := reach_live hI0 hc
                exact ⟨oc, oc, hoc, by rw [lookup_eraseCell_ne h e]; exact hoc, rfl, rfl, rfl⟩
              have hI1 : RcInv (h.eraseCell a) (o.objs ++ T) := by
                obtain ⟨hP, hN, hC⟩ := hI
                refine ⟨cellsPos_eraseCell hP a, keysNodup_eraseCell hN a, fun c => ?_⟩
                have hr := refs_erase hN hl c
                have hCc := hC c
                rw [pc_append, pc_replicate] at hCc
                rw [pc_append]
                by_cases hc : a = c
                · subst hc; rw [rcOf_erase_self]; rw [rcOf_lookup hl] at hCc
                  simp only [↓reduceIte] at hCc; omega
                · rw [rcOf_erase_ne _ hc]
                  simp only [Val.ptr.injEq, hc, ↓reduceIte] at hCc; omega
              exact pres_trans hP1 (hL f' rfl hI1 hD) (fun _ h => h)
    | word _ _ => simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD; exact pres_refl hI0
    | imm _ => simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD; exact pres_refl hI0
    | unit => simp only [heapRcDecAux, Option.some.injEq] at hD; subst hD; exact pres_refl hI0

theorem heapRcDecAux_pres : ∀ (f : Nat) {h h' : Heap} {v : Val} {n : Nat} {T : List Val},
    RcInv h (List.replicate n v ++ T) → heapRcDecAux f h v n = some h' → Pres T h h'
  | 0, _, _, _, _, _, hI, hD => heapRcDecAux_pres_of 0 (fun _ e => absurd e (by omega)) hI hD
  | f + 1, _, _, _, _, _, hI, hD => heapRcDecAux_pres_of (f + 1) (fun f' e => by
      obtain rfl : f = f' := by omega
      exact heapRcDecList_pres_of f (heapRcDecAux_pres f)) hI hD

/-- **Hardest lemma (reachability part).** Spending owned tokens never frees or changes a cell
    reachable from the remaining tokens. -/
theorem heapRcDec_pres {h h' : Heap} {v : Val} {n : Nat} {T : List Val}
    (hI : RcInv h (List.replicate n v ++ T)) (hD : heapRcDec h v n = some h') : Pres T h h' :=
  heapRcDecAux_pres _ hI hD

/-- **The fused site.** When the spent token is the last reference (`rc = 1`), the freed cell is
    referenced by no cell and by no remaining token, so nothing reachable from them is the cell. -/
theorem fused_unreachable {h : Heap} {a : Addr} {o : HeapObj} {T : List Val}
    (hI : RcInv h (.ptr a :: T)) (hl : h.lookup? a = some o) (h1 : o.rc = 1) :
    ¬ Reach T h a ∧ refs h a = 0 ∧ pc a T = 0 := by
  have hI' : RcInv h (List.replicate 1 (.ptr a) ++ T) := by simpa using hI
  have hrc : rcOf h a = 1 := by rw [rcOf_lookup hl, h1]
  have hC := hI'.2.2 a
  rw [pc_append, pc_replicate, hrc] at hC
  simp only [↓reduceIte] at hC
  exact ⟨not_reach_of_exact hI' hrc, by omega, by omega⟩

end LeanNative.Proofs.Passes.Own
