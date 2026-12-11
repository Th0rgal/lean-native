import LeanNative.Proofs.Passes.InlineFrag
import LeanNative.Proofs.Passes.ValNormPost

/-!
# Facts for the `cases`-folding simulation (`LeanNative.Proofs.Passes.InlineFoldFacts`)

`InlineCases.foldCasesCode kenv` keeps a table `kenv` of known bindings (`x = lit l` or
`x = ctor tag objs scs`) and resolves `cases x` statically. The optimized code runs in the same
environment and heap as the reference code, so the simulation only has to show that every recorded
fact holds:

* `FactOK env h x kb`, `KValid kenv env h`: each fact holds. A `ctor` fact names a live cell below
  `nextAddr` whose tag, fields and (clamped) scalars match the recorded variables, and whose fields are
  well-formed (so the folded `copy`s cannot get stuck).
* Preservation: rebinding a variable (`kvalid_erase_bind`); heap steps that only add cells or bump
  reference counts (`HeapPres`, `heapPres_alloc`, `heapPres_rcInc`); dropping ctor facts makes the
  table independent of the heap (`kvalid_clear`).
-/

namespace LeanNative.Proofs.Passes.InlineFold

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.InlineFrag
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-- One recorded fact holds. -/
def FactOK (env : VarEnv) (h : Heap) (x : VarId) : KnownBinding → Prop
  | .lit l => env.lookup? x = some (evalLit l)
  | .ctor tag objs scs => ∃ a o, env.lookup? x = some (.ptr a) ∧ a < h.nextAddr ∧
      h.lookup? a = some o ∧ o.tag = tag ∧ objs.mapM env.lookup? = some o.objs ∧
      scs.map Prod.snd = o.scalars.map Prod.fst ∧
      (scs.map Prod.fst).mapM env.lookup? = some (o.scalars.map fun p => Val.word p.1 (p.1.clamp p.2)) ∧
      ∀ v ∈ o.objs, valWellFormed h v = true

/-- Every recorded fact holds. -/
def KValid (kenv : KnownEnv) (env : VarEnv) (h : Heap) : Prop := ∀ p ∈ kenv, FactOK env h p.1 p.2

/-- The variables a fact mentions. -/
def factVars (x : VarId) : KnownBinding → List VarId
  | .lit _ => [x]
  | .ctor _ objs scs => x :: objs ++ scs.map Prod.fst

theorem mapM_congr {env env' : VarEnv} :
    ∀ {l : List VarId}, (∀ y ∈ l, env'.lookup? y = env.lookup? y) → l.mapM env'.lookup? = l.mapM env.lookup?
  | [], _ => rfl
  | y :: ys, hy => by
    simp only [List.mapM_cons, hy y (List.mem_cons_self ..),
      mapM_congr (fun z hz => hy z (List.mem_cons_of_mem _ hz))]

theorem factOK_congr {env env' : VarEnv} {h : Heap} {x : VarId} :
    ∀ {kb : KnownBinding}, (∀ y ∈ factVars x kb, env'.lookup? y = env.lookup? y) →
      FactOK env h x kb → FactOK env' h x kb
  | .lit _, hy, hf => by
    simp only [FactOK, factVars] at *; rw [hy x (List.mem_singleton_self _)]; exact hf
  | .ctor _ objs scs, hy, hf => by
    simp only [FactOK, factVars] at *
    obtain ⟨a, o, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hf
    refine ⟨a, o, ?_, h2, h3, h4, ?_, h6, ?_, h8⟩
    · rw [hy x (by simp)]; exact h1
    · rw [mapM_congr (fun z hz => hy z (by simp [hz]))]; exact h5
    · rw [mapM_congr (fun z hz => hy z (by simp_all))]; exact h7

/-- Facts that survive `eraseKnown kenv x` do not mention `x`. -/
theorem mem_eraseKnown {kenv : KnownEnv} {x : VarId} {p : VarId × KnownBinding}
    (hp : p ∈ eraseKnown kenv x) : p ∈ kenv ∧ x ∉ factVars p.1 p.2 := by
  unfold eraseKnown at hp
  obtain ⟨hm, hc⟩ := List.mem_filter.mp hp
  refine ⟨hm, ?_⟩
  obtain ⟨y, kb⟩ := p
  cases kb with
  | lit l =>
    simp only [Bool.and_true, bne_iff_ne, ne_eq] at hc
    simp only [factVars, List.mem_singleton]; exact fun e => hc e.symm
  | ctor t objs scs =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have h2' : x ∉ objs := by simpa using h2
    simp only [factVars, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, not_or]
    refine ⟨fun e => h1 e.symm, h2', fun ⟨q, hq, he⟩ => ?_⟩
    simp only [List.any_eq_false, beq_iff_eq] at h3
    exact h3 q hq he

theorem kvalid_erase_bind {kenv : KnownEnv} {env : VarEnv} {h : Heap} (hK : KValid kenv env h)
    (x : VarId) (v : Val) : KValid (eraseKnown kenv x) (env.bind x v) h := by
  intro p hp
  obtain ⟨hm, hx⟩ := mem_eraseKnown hp
  refine factOK_congr (fun y hy => ?_) (hK p hm)
  rw [lookup_bind]
  have : y ≠ x := fun e => hx (e ▸ hy)
  simp [this]

/-- Erasing a list of variables: the surviving facts avoid all of them. -/
theorem mem_foldl_eraseKnown : ∀ {L : List VarId} {kenv : KnownEnv} {p : VarId × KnownBinding},
    p ∈ L.foldl eraseKnown kenv → p ∈ kenv ∧ ∀ x ∈ L, x ∉ factVars p.1 p.2
  | [], _, _, hp => ⟨hp, fun _ h => absurd h List.not_mem_nil⟩
  | x :: L, kenv, p, hp => by
    obtain ⟨h1, h2⟩ := mem_foldl_eraseKnown (L := L) hp
    obtain ⟨h3, h4⟩ := mem_eraseKnown h1
    refine ⟨h3, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h4
    · exact h2 y hy

theorem kvalid_foldl_erase {kenv : KnownEnv} {env env' : VarEnv} {h : Heap} (hK : KValid kenv env h)
    {L : List VarId} (hag : ∀ y, y ∉ L → env'.lookup? y = env.lookup? y) :
    KValid (L.foldl eraseKnown kenv) env' h := by
  intro p hp
  obtain ⟨hm, hx⟩ := mem_foldl_eraseKnown hp
  exact factOK_congr (fun y hy => hag y (fun hL => hx y hL hy)) (hK p hm)

theorem foldl_bind_agree : ∀ (ps : List (VarId × Val)) (env : VarEnv) (y : VarId), y ∉ ps.map Prod.fst →
    (ps.foldl (fun e (q : VarId × Val) => e.bind q.1 q.2) env).lookup? y = env.lookup? y
  | [], _, _, _ => rfl
  | q :: ps, env, y, hy => by
    simp only [List.map_cons, List.mem_cons, not_or] at hy
    simp only [List.foldl_cons]
    rw [foldl_bind_agree ps _ y hy.2, lookup_bind]
    simp [hy.1]

/-- Dropping ctor facts: what is left only mentions literals, independent of the heap. -/
theorem kvalid_clear {kenv : KnownEnv} {env : VarEnv} {h : Heap} (hK : KValid kenv env h) (h' : Heap) :
    KValid (clearCtorFacts kenv) env h' := by
  intro p hp
  unfold clearCtorFacts at hp
  obtain ⟨hm, hc⟩ := List.mem_filter.mp hp
  obtain ⟨y, kb⟩ := p
  cases kb with
  | lit l => exact hK _ hm
  | ctor _ _ _ => simp at hc

theorem kvalid_nil (env : VarEnv) (h : Heap) : KValid [] env h := fun _ hp => absurd hp List.not_mem_nil

/-! ## Heap steps that keep every recorded cell -/

/-- `h'` keeps every live cell of `h` below `h.nextAddr` (up to its reference count). -/
def HeapPres (h h' : Heap) : Prop :=
  h.nextAddr ≤ h'.nextAddr ∧ Grows h h' ∧
    ∀ a o, a < h.nextAddr → h.lookup? a = some o →
      ∃ o', h'.lookup? a = some o' ∧ o'.tag = o.tag ∧ o'.objs = o.objs ∧ o'.scalars = o.scalars

theorem heapPres_refl (h : Heap) : HeapPres h h :=
  ⟨Nat.le_refl _, grows_refl h, fun _ o _ hl => ⟨o, hl, rfl, rfl, rfl⟩⟩

theorem kvalid_heapPres {kenv : KnownEnv} {env : VarEnv} {h h' : Heap} (hK : KValid kenv env h)
    (hP : HeapPres h h') : KValid kenv env h' := by
  intro p hp
  have hf := hK p hp
  obtain ⟨y, kb⟩ := p
  cases kb with
  | lit l => exact hf
  | ctor t objs scs =>
    obtain ⟨a, o, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hf
    obtain ⟨o', h3', e1, e2, e3⟩ := hP.2.2 a o h2 h3
    exact ⟨a, o', h1, Nat.lt_of_lt_of_le h2 hP.1, h3', e1 ▸ h4, e2 ▸ h5, e3 ▸ h6, e3 ▸ h7,
      fun v hv => wf_grow hP.2.1 (h8 v (e2 ▸ hv))⟩

theorem lookup_writeCell_ne {h : Heap} {a b : Addr} {o : HeapObj} (hne : b ≠ a) :
    (h.writeCell a o).lookup? b = h.lookup? b := by
  have : (a == b) = false := by simpa using Ne.symm hne
  simp only [Heap.lookup?, Heap.writeCell, List.find?_cons, this, List.find?_filter]
  have hf : (fun q : Addr × HeapObj => decide ((q.1 != a) = true ∧ (q.1 == b) = true)) =
      (fun q => q.1 == b) := by
    funext q
    by_cases hq : q.1 = b
    · simp [hq, hne]
    · simp [hq]
  rw [hf]

theorem lookup_writeCell_eq {h : Heap} {a : Addr} {o : HeapObj} (ho : 1 ≤ o.rc) :
    (h.writeCell a o).lookup? a = some o := by
  simp [Heap.lookup?, Heap.writeCell, ho]

theorem heapPres_alloc {h h' : Heap} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hA : heapAlloc h tag objs scs = some (v, h')) :
    HeapPres h h' ∧ v = .ptr h.nextAddr ∧ h'.nextAddr = h.nextAddr + 1 ∧
      h'.lookup? h.nextAddr = some { rc := 1, tag := tag, objs := objs, scalars := scs } ∧
      ∀ w ∈ objs, valWellFormed h w = true := by
  unfold heapAlloc at hA
  split at hA
  · cases hA
  · rename_i hall
    simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨rfl, rfl⟩ := hA
    have hall' : ∀ w ∈ objs, valWellFormed h w = true := by simpa using hall
    have hg : Grows h { (h.writeCell h.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs })
        with nextAddr := h.nextAddr + 1 } := writeCell_grows (Nat.le_refl 1)
    refine ⟨⟨Nat.le_succ _, hg, fun a o ha hl => ⟨o, ?_, rfl, rfl, rfl⟩⟩, rfl, rfl, ?_, hall'⟩
    · show (h.writeCell _ _).lookup? a = some o
      rw [lookup_writeCell_ne (Nat.ne_of_lt ha)]; exact hl
    · show (h.writeCell _ _).lookup? _ = _
      exact lookup_writeCell_eq (Nat.le_refl 1)

theorem heapPres_rcInc {h h' : Heap} {v : Val} {n : Nat} (hI : heapRcInc h v n = some h') :
    HeapPres h h' := by
  unfold heapRcInc at hI
  split at hI
  · split at hI
    · cases hI; exact heapPres_refl h
    · cases hI
  · split at hI
    · cases hI; exact heapPres_refl h
    · cases hI; exact heapPres_refl h
    · cases hI; exact heapPres_refl h
    · rename_i a
      split at hI
      · cases hI
      · rename_i o hl
        cases hI
        have ho : 1 ≤ o.rc := by
          simp only [Heap.lookup?] at hl; split at hl
          · split at hl
            · rename_i hge; cases hl; omega
            · cases hl
          · cases hl
        refine ⟨Nat.le_refl _, writeCell_grows (by simp; omega), fun b o' _ hb => ?_⟩
        by_cases hab : b = a
        · subst hab
          rw [hl] at hb; cases hb
          exact ⟨_, lookup_writeCell_eq (by simp; omega), rfl, rfl, rfl⟩
        · exact ⟨o', by rw [lookup_writeCell_ne hab]; exact hb, rfl, rfl, rfl⟩

end LeanNative.Proofs.Passes.InlineFold
