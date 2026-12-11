import LeanNative.Proofs.Passes.HeapRenameEnv
import LeanNative.Proofs.Passes.HeapRenameOps
import LeanNative.Transform.UnboxScalarTuple

/-!
# UnboxScalarTuple: facts tracked by `UnboxEnv` (`LeanNative.Proofs.Passes.UnboxFacts`)

`UFacts u env h`: every boxed-scalar entry of `u` describes a `box` result in `env`
(`BoxFact`) and every local-tuple entry describes a live cell of `h` with the recorded
tag, fields and scalars (`TupleFact`). Facts are stated on the reference side.
Maintenance: erasure (`ufacts_erase_list`), clearing tuples (`ufacts_clear`), `bindBox`
(`ufacts_bindBox`), allocation (`ufacts_bindTuple`), heap changes that keep cell contents
(`tupleFact_heap`). Uses: `lookupBox_fact`, `lookupObjField_fact`, `lookupScalarField_fact`.
-/

namespace LeanNative.Proofs.Passes.UnboxSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

theorem sty_eq_of_beq {s t : ScalarTy} (h : (s == t) = true) : s = t := by
  cases s <;> cases t <;> first | rfl | exact absurd h (by decide)

theorem sty_beq_self (s : ScalarTy) : (s == s) = true := by cases s <;> rfl

/-! ## Facts -/

def BoxFact (env : VarEnv) : VarId × ScalarTy × VarId → Prop
  | (b, s, src) => s.bits ≤ 32 ∧
      ∃ a, env.lookup? src = some (.word s a) ∧ env.lookup? b = some (.imm (s.clamp a).toNat)

def TupleFact (env : VarEnv) (h : Heap) : VarId × Nat × List VarId × List (VarId × ScalarTy) → Prop
  | (t, tag, objs, scs) => ∃ a o, env.lookup? t = some (.ptr a) ∧ h.lookup? a = some o ∧
      o.tag = tag ∧ objs.mapM env.lookup? = some o.objs ∧ (∀ v ∈ o.objs, valWellFormed h v = true) ∧
      scs.mapM (scRead env) = some o.scalars

def UFacts (u : UnboxEnv) (env : VarEnv) (h : Heap) : Prop :=
  (∀ f ∈ u.boxedScalars, BoxFact env f) ∧ (∀ f ∈ u.localTuples, TupleFact env h f)

theorem ufacts_empty (env : VarEnv) (h : Heap) : UFacts {} env h :=
  ⟨fun _ hf => by simp at hf, fun _ hf => by simp at hf⟩

/-! ## Congruence -/

theorem mapM_congr' {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x List.mem_cons_self,
      mapM_congr' (xs := xs) (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem mapM_bind_notin' {env : VarEnv} {x : VarId} {v : Val} :
    ∀ {xs : List VarId}, xs.contains x = false → xs.mapM (env.bind x v).lookup? = xs.mapM env.lookup?
  | [], _ => rfl
  | y :: ys, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    have hyx : ¬ y = x := fun e => h.1 e.symm
    simp only [List.mapM_cons, lookup_bind, hyx, ↓reduceIte,
      mapM_bind_notin' (xs := ys) (by simpa using h.2)]

theorem boxFact_congr {env env' : VarEnv} {f : VarId × ScalarTy × VarId} (hf : BoxFact env f)
    (h1 : env'.lookup? f.1 = env.lookup? f.1) (h2 : env'.lookup? f.2.2 = env.lookup? f.2.2) :
    BoxFact env' f := by
  obtain ⟨b, s, src⟩ := f
  obtain ⟨hb, a, ha, hb'⟩ := hf
  exact ⟨hb, a, h2 ▸ ha, h1 ▸ hb'⟩

theorem tupleFact_congr {env env' : VarEnv} {h : Heap}
    {f : VarId × Nat × List VarId × List (VarId × ScalarTy)} (hf : TupleFact env h f)
    (h1 : env'.lookup? f.1 = env.lookup? f.1) (h2 : ∀ x ∈ f.2.2.1, env'.lookup? x = env.lookup? x)
    (h3 : ∀ p ∈ f.2.2.2, env'.lookup? p.1 = env.lookup? p.1) : TupleFact env' h f := by
  obtain ⟨t, tag, objs, scs⟩ := f
  obtain ⟨a, o, ht, ho, htag, hobjs, hwf, hscs⟩ := hf
  refine ⟨a, o, h1 ▸ ht, ho, htag, (mapM_congr' h2).trans hobjs, hwf, ?_⟩
  rw [← hscs]
  apply mapM_congr'
  intro p hp
  obtain ⟨x, s⟩ := p
  simp only [scRead, h3 _ hp]

/-- Heap changes that keep every live cell's tag, fields and scalars preserve tuple facts. -/
theorem tupleFact_heap {env : VarEnv} {h h' : Heap}
    (hk : ∀ a o, h.lookup? a = some o → ∃ o', h'.lookup? a = some o' ∧ o'.tag = o.tag ∧
      o'.objs = o.objs ∧ o'.scalars = o.scalars)
    {f : VarId × Nat × List VarId × List (VarId × ScalarTy)} (hf : TupleFact env h f) :
    TupleFact env h' f := by
  obtain ⟨t, tag, objs, scs⟩ := f
  obtain ⟨a, o, ht, ho, htag, hobjs, hwf, hscs⟩ := hf
  obtain ⟨o', ho', e1, e2, e3⟩ := hk a o ho
  refine ⟨a, o', ht, ho', e1.trans htag, e2 ▸ hobjs, fun v hv => ?_, e3 ▸ hscs⟩
  rw [e2] at hv
  have := hwf v hv
  cases v with
  | ptr b =>
    simp only [valWellFormed, Heap.isLive] at this ⊢
    cases hb : h.lookup? b with
    | none => rw [hb] at this; simp at this
    | some ob => obtain ⟨ob', hb', -⟩ := hk b ob hb; simp [hb']
  | word _ _ => rfl
  | imm _ => rfl
  | unit => rfl

/-! ## Erasure -/

theorem mem_erase_box {u : UnboxEnv} {x : VarId} {f : VarId × ScalarTy × VarId}
    (hf : f ∈ (u.erase x).boxedScalars) : f ∈ u.boxedScalars ∧ f.1 ≠ x ∧ f.2.2 ≠ x := by
  obtain ⟨b, s, src⟩ := f
  simp only [UnboxEnv.erase, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
  exact ⟨hf.1, hf.2.1, hf.2.2⟩

theorem mem_erase_tuple {u : UnboxEnv} {x : VarId}
    {f : VarId × Nat × List VarId × List (VarId × ScalarTy)} (hf : f ∈ (u.erase x).localTuples) :
    f ∈ u.localTuples ∧ f.1 ≠ x ∧ x ∉ f.2.2.1 ∧ ∀ p ∈ f.2.2.2, p.1 ≠ x := by
  obtain ⟨t, tag, objs, scs⟩ := f
  simp only [UnboxEnv.erase, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at hf
  refine ⟨hf.1, hf.2.1.1, ?_, ?_⟩
  · have := hf.2.1.2; simpa using this
  · intro p hp e
    have := hf.2.2
    rw [List.any_eq_false] at this
    exact this p hp (by simp [e])

theorem mem_foldl_erase_box :
    ∀ (xs : List VarId) {u : UnboxEnv} {f : VarId × ScalarTy × VarId},
      f ∈ (xs.foldl UnboxEnv.erase u).boxedScalars → f ∈ u.boxedScalars ∧ f.1 ∉ xs ∧ f.2.2 ∉ xs
  | [], _, _, hf => ⟨hf, by simp, by simp⟩
  | x :: xs, u, f, hf => by
    obtain ⟨h1, h2, h3⟩ := mem_foldl_erase_box xs hf
    obtain ⟨h4, h5, h6⟩ := mem_erase_box h1
    refine ⟨h4, ?_, ?_⟩ <;> simp only [List.mem_cons, not_or] <;> exact ⟨by assumption, by assumption⟩

theorem mem_foldl_erase_tuple :
    ∀ (xs : List VarId) {u : UnboxEnv} {f : VarId × Nat × List VarId × List (VarId × ScalarTy)},
      f ∈ (xs.foldl UnboxEnv.erase u).localTuples → f ∈ u.localTuples ∧
        ∀ x ∈ xs, f.1 ≠ x ∧ x ∉ f.2.2.1 ∧ ∀ p ∈ f.2.2.2, p.1 ≠ x
  | [], _, _, hf => ⟨hf, by simp⟩
  | x :: xs, u, f, hf => by
    obtain ⟨h1, h2⟩ := mem_foldl_erase_tuple xs hf
    obtain ⟨h4, h5⟩ := mem_erase_tuple h1
    refine ⟨h4, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h5
    · exact h2 y hy

/-- Facts survive erasing `xs` and rebinding variables of `xs`. -/
theorem ufacts_erase_list {u : UnboxEnv} {env env' : VarEnv} {h : Heap} (xs : List VarId)
    (hF : UFacts u env h) (hagree : ∀ y, y ∉ xs → env'.lookup? y = env.lookup? y) :
    UFacts (xs.foldl UnboxEnv.erase u) env' h := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mem_foldl_erase_box xs hf
    exact boxFact_congr (hF.1 f h1) (hagree _ h2) (hagree _ h3)
  · obtain ⟨h1, h2⟩ := mem_foldl_erase_tuple xs hf
    refine tupleFact_congr (hF.2 f h1) (hagree _ fun hm => (h2 _ hm).1 rfl)
      (fun x hx => hagree _ fun hm => (h2 _ hm).2.1 hx)
      (fun p hp => hagree _ fun hm => (h2 _ hm).2.2 p hp rfl)

theorem ufacts_erase {u : UnboxEnv} {env env' : VarEnv} {h : Heap} (x : VarId)
    (hF : UFacts u env h) (hagree : ∀ y, y ≠ x → env'.lookup? y = env.lookup? y) :
    UFacts (u.erase x) env' h :=
  ufacts_erase_list [x] hF (fun y hy => hagree y (by simpa using hy))

theorem ufacts_bind {u : UnboxEnv} {env : VarEnv} {h : Heap} (x : VarId) (v : Val)
    (hF : UFacts u env h) : UFacts (u.erase x) (env.bind x v) h :=
  ufacts_erase x hF (fun y hy => by rw [lookup_bind]; simp [hy])

/-- Box facts do not depend on the heap. -/
theorem ufacts_clear {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h) (h' : Heap) :
    UFacts { u with localTuples := [] } env h' :=
  ⟨hF.1, fun _ hf => by simp at hf⟩

theorem ufacts_heap {u : UnboxEnv} {env : VarEnv} {h h' : Heap} (hF : UFacts u env h)
    (hk : ∀ a o, h.lookup? a = some o → ∃ o', h'.lookup? a = some o' ∧ o'.tag = o.tag ∧
      o'.objs = o.objs ∧ o'.scalars = o.scalars) : UFacts u env h' :=
  ⟨hF.1, fun f hf => tupleFact_heap hk (hF.2 f hf)⟩

/-! ## New facts -/

theorem ufacts_bindBox {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h) {dst src : VarId}
    {s : ScalarTy} {a : BitVec 64} (hs : s.bits ≤ 32) (hsrc : env.lookup? src = some (.word s a)) :
    UFacts (u.bindBox dst s src) (env.bind dst (.imm (s.clamp a).toNat)) h := by
  have h1 := ufacts_bind dst (.imm (s.clamp a).toNat) hF
  unfold UnboxEnv.bindBox
  by_cases e : (dst == src) = true
  · simp only [e, ↓reduceIte]; exact h1
  · simp only [e, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun f hf => ?_, h1.2⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · have hne : src ≠ dst := fun h => e (by simp [h])
      refine ⟨hs, a, ?_, ?_⟩
      · rw [lookup_bind]; simp [hne, hsrc]
      · rw [lookup_bind]; simp
    · exact h1.1 f hf

theorem heapAlloc_keep {h h' : Heap} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hA : heapAlloc h tag objs scs = some (v, h'))
    (hlive : ∀ a, h.isLive a = true → a < h.nextAddr) :
    ∀ a o, h.lookup? a = some o → ∃ o', h'.lookup? a = some o' ∧ o'.tag = o.tag ∧
      o'.objs = o.objs ∧ o'.scalars = o.scalars := by
  intro a o ho
  unfold heapAlloc at hA
  split at hA
  · cases hA
  · simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨-, rfl⟩ := hA
    have hlt := hlive a (by simp [Heap.isLive, ho])
    refine ⟨o, ?_, rfl, rfl, rfl⟩
    show (h.writeCell h.nextAddr _).lookup? a = some o
    rw [lookup_writeCell_ne _ _ (Nat.ne_of_gt hlt)]
    exact ho

theorem valWellFormed_writeCell {h : Heap} {a : Addr} {o : HeapObj} (ho : 1 ≤ o.rc) :
    ∀ {w : Val}, valWellFormed h w = true → valWellFormed (h.writeCell a o) w = true
  | .ptr b, hw => by
    simp only [valWellFormed, Heap.isLive] at hw ⊢
    by_cases e : a = b
    · subst e; simp [lookup_writeCell_self _ _ _ ho]
    · rw [lookup_writeCell_ne _ _ e]; exact hw
  | .word _ _, _ => rfl
  | .imm _, _ => rfl
  | .unit, _ => rfl

theorem heapAlloc_cell {h h' : Heap} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hA : heapAlloc h tag objs scs = some (v, h')) :
    v = .ptr h.nextAddr ∧ h'.lookup? h.nextAddr = some { rc := 1, tag := tag, objs := objs, scalars := scs } ∧
      ∀ w ∈ objs, valWellFormed h' w = true := by
  unfold heapAlloc at hA
  split at hA
  · cases hA
  · rename_i hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨rfl, rfl⟩ := hA
    refine ⟨rfl, lookup_writeCell_self _ _ _ (Nat.le_refl 1), fun w hw' => ?_⟩
    simp only [Bool.not_eq_true', List.all_eq_false, not_exists, not_and] at hw
    have := hw w hw'
    exact valWellFormed_writeCell (h := h) (a := h.nextAddr)
      (o := { rc := 1, tag := tag, objs := objs, scalars := scs }) (Nat.le_refl 1)
      (by simpa using this)

theorem ufacts_bindTuple {u : UnboxEnv} {env : VarEnv} {h h' : Heap} (hF : UFacts u env h)
    {dst : VarId} {tag : Nat} {objs : List VarId} {scs : List (VarId × ScalarTy)} {objVals : List Val}
    {scPairs : List (ScalarTy × BitVec 64)} (a : Addr) {o : HeapObj}
    (hkeep : ∀ a o, h.lookup? a = some o → ∃ o', h'.lookup? a = some o' ∧ o'.tag = o.tag ∧
      o'.objs = o.objs ∧ o'.scalars = o.scalars)
    (hobjs : objs.mapM env.lookup? = some objVals) (hscs : scs.mapM (scRead env) = some scPairs)
    (hcell : h'.lookup? a = some o) (htag : o.tag = tag) (hov : o.objs = objVals)
    (hos : o.scalars = scPairs) (hwf : ∀ w ∈ objVals, valWellFormed h' w = true) :
    UFacts (u.bindTuple dst tag objs scs) (env.bind dst (.ptr a)) h' := by
  have h1 := ufacts_heap (ufacts_bind dst (.ptr a) hF) hkeep
  unfold UnboxEnv.bindTuple
  by_cases e : (objs.contains dst || scs.any (·.1 == dst)) = true
  · simp only [e, ↓reduceIte]; exact h1
  · simp only [e, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at e
    refine ⟨h1.1, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · refine ⟨a, o, by rw [lookup_bind]; simp, hcell, htag, ?_, hov ▸ hwf, ?_⟩
      · rw [mapM_bind_notin' e.1, hobjs, hov]
      · rw [hos, ← hscs]
        apply mapM_congr'
        intro p hp
        obtain ⟨x, s⟩ := p
        have hx : x ≠ dst := fun hx => by
          have := e.2; rw [List.any_eq_false] at this; exact this _ hp (by simp [hx])
        simp only [scRead, lookup_bind, hx, ↓reduceIte]
    · exact h1.2 f hf

end LeanNative.Proofs.Passes.UnboxSim
