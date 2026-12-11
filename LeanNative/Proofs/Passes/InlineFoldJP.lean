import LeanNative.Proofs.Passes.InlineFoldCases

/-!
# `cases` folding: recorded facts and join points (`LeanNative.Proofs.Passes.InlineFoldJP`)

* `kvalid_lit`, `kvalid_copy`, `kvalid_alloc`: the table that `foldCasesCode` passes on after
  `letLit`, `copy` and `alloc` is valid.
* `FJPRel`, `FJpsRel`: an optimized join point is the reference join point with its body folded under a
  table `K` of literal facts. These facts hold in the captured environment and do not mention the
  parameters, so they still hold after the jump binds the parameters (`kvalid_jmp`).
-/

namespace LeanNative.Proofs.Passes.InlineFold

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.InlineCases
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.InlineFrag
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind mapM_cons_some)

theorem lookupKnown_mem {kenv : KnownEnv} {x : VarId} {kb : KnownBinding}
    (h : lookupKnown? kenv x = some kb) : (x, kb) ∈ kenv := by
  unfold lookupKnown? at h
  cases hf : kenv.find? (·.1 == x) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hx : p.1 = x := by simpa using List.find?_some hf
    obtain ⟨y, kb'⟩ := p
    simp only at hx h; subst hx; subst h; exact hm

theorem kvalid_lit {kenv : KnownEnv} {env : VarEnv} {h : Heap} (hK : KValid kenv env h) (dst : VarId)
    (l : Lit) : KValid (bindKnown kenv dst (.lit l)) (env.bind dst (evalLit l)) h := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · simp [FactOK, lookup_bind]
  · exact kvalid_erase_bind hK dst _ p hp

/-- The table after `dst := copy src`. -/
theorem kvalid_copy {kenv : KnownEnv} {env : VarEnv} {h : Heap} (hK : KValid kenv env h)
    {dst src : VarId} {v : Val} (hv : env.lookup? src = some v) :
    KValid (if dst == src then kenv else match lookupKnown? kenv src with
      | some (.lit l) => bindKnown kenv dst (.lit l)
      | _ => eraseKnown kenv dst) (env.bind dst v) h := by
  by_cases he : dst = src
  · subst he
    simp only [beq_self_eq_true, ↓reduceIte]
    intro p hp
    refine factOK_congr (fun y _ => ?_) (hK p hp)
    rw [lookup_bind]; split <;> simp_all
  · have : (dst == src) = false := by simpa using he
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i l hl
      have hf := hK _ (lookupKnown_mem hl)
      simp only [FactOK] at hf
      rw [hv] at hf; cases hf
      exact kvalid_lit hK dst l
    · exact kvalid_erase_bind hK dst v

/-- The table after `dst := alloc tag objs scs`. -/
theorem kvalid_alloc {kenv : KnownEnv} {env : VarEnv} {h h' : Heap} (hK : KValid kenv env h)
    (hN : EnvNorm env) {dst : VarId} {tag : Nat} {objs : List VarId} {scs : List (VarId × ScalarTy)}
    {objVals : List Val} {scPairs : List (ScalarTy × BitVec 64)} {v : Val}
    (hob : objs.mapM env.lookup? = some objVals)
    (hsc : scs.mapM (fun (x, s) => do
        match ← env.lookup? x with
        | .word s' bv => if s == s' then some (s, s.clamp bv) else none
        | _ => none) = some scPairs)
    (hA : heapAlloc h tag objVals scPairs = some (v, h')) :
    KValid (bindKnownCtorSafe kenv dst tag objs scs) (env.bind dst v) h' := by
  obtain ⟨hP, rfl, hn, hl, hw⟩ := heapPres_alloc hA
  have hK' := kvalid_heapPres (kvalid_erase_bind hK dst (.ptr h.nextAddr)) hP
  unfold bindKnownCtorSafe
  split
  · exact hK'
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    have hc1 : dst ∉ objs := by simpa using hc.1
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨h1, h2⟩ := alloc_scalars hN hsc
      have hno : ∀ y ∈ objs, y ≠ dst := fun y hy e => hc1 (e ▸ hy)
      have hns : ∀ y ∈ scs.map Prod.fst, y ≠ dst := by
        intro y hy e
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        have : (scs.any fun x => x.1 == dst) = true := List.any_eq_true.mpr ⟨q, hq, by simp [e]⟩
        rw [hc.2] at this; cases this
      refine ⟨h.nextAddr, _, by simp [lookup_bind], by rw [hn]; exact Nat.lt_succ_self _, hl, rfl, ?_, h1, ?_, ?_⟩
      · exact (mapM_congr (fun y hy => by rw [lookup_bind]; simp [hno y hy])).trans hob
      · exact (mapM_congr (fun y hy => by rw [lookup_bind]; simp [hns y hy])).trans h2
      · exact fun w hw' => wf_grow hP.2.1 (hw w hw')
    · exact hK' p hp

/-! ## Join points -/

/-- Literal facts that hold in `cap` and avoid the parameters `ps`. -/
def LitK (K : KnownEnv) (cap : VarEnv) (ps : List Param) : Prop :=
  ∀ p ∈ K, (∃ l, p.2 = .lit l ∧ cap.lookup? p.1 = some (evalLit l)) ∧ ∀ q ∈ ps, q.id ≠ p.1

mutual
/-- An optimized join point is the reference one with its body folded under literal facts. -/
def FJPRel : JPEntry → JPEntry → Prop
  | .mk i ps cap cj b, .mk i' ps' cap' cj' b' =>
    i' = i ∧ ps' = ps ∧ cap' = cap ∧ FJpsRel cj cj' ∧ rcFreeCode b = true ∧
      ∃ K, b' = foldCasesCode K b ∧ LitK K cap ps

/-- Pointwise `FJPRel`. -/
def FJpsRel : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | a :: r, b :: s => FJPRel a b ∧ FJpsRel r s
  | _, _ => False
end

theorem fjpRel_id : ∀ {a b : JPEntry}, FJPRel a b → a.id = b.id
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by simp only [FJPRel] at h; simp [JPEntry.id, h.1]

theorem fjpsRel_filter (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry}, FJpsRel l1 l2 →
      FJpsRel (l1.filter (fun e => e.id != id)) (l2.filter (fun e => e.id != id))
  | [], [], _ => trivial
  | a :: r, b :: s, h => by
    have hid := fjpRel_id h.1
    simp only [List.filter_cons, hid]
    split
    · exact ⟨h.1, fjpsRel_filter id h.2⟩
    · exact fjpsRel_filter id h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem fjpsRel_find (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry} {e1 : JPEntry}, FJpsRel l1 l2 →
      l1.find? (fun e => e.id == id) = some e1 →
      ∃ e2, l2.find? (fun e => e.id == id) = some e2 ∧ FJPRel e1 e2
  | [], _, _, _, h => by simp at h
  | a :: r, b :: s, e1, hR, h => by
    have hid := fjpRel_id hR.1
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← hid]
    split at h
    · cases h; exact ⟨b, rfl, hR.1⟩
    · exact fjpsRel_find id hR.2 h
  | _ :: _, [], _, hR, _ => hR.elim

theorem bindParamList_agree :
    ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv}, bindParamList ps vs env = some env' →
      ∀ y, (∀ q ∈ ps, q.id ≠ y) → env'.lookup? y = env.lookup? y
  | [], [], _, _, hb, _, _ => by simp only [bindParamList, Option.some.injEq] at hb; subst hb; rfl
  | [], _ :: _, _, _, hb, _, _ => by simp [bindParamList] at hb
  | _ :: _, [], _, _, hb, _, _ => by simp [bindParamList] at hb
  | p :: ps, v :: vs, env, env', hb, y, hy => by
    simp only [bindParamList] at hb
    rw [bindParamList_agree hb y (fun q hq => hy q (List.mem_cons_of_mem _ hq)), lookup_bind]
    simp [Ne.symm (hy p List.mem_cons_self)]

/-- After a jump, the join point's literal facts hold in the new environment. -/
theorem kvalid_jmp {K : KnownEnv} {cap env' : VarEnv} {ps : List Param} {vs : List Val} (h : Heap)
    (hK : LitK K cap ps) (hb : bindParamList ps vs cap = some env') : KValid K env' h := by
  intro p hp
  obtain ⟨⟨l, hl, hv⟩, hq⟩ := hK p hp
  obtain ⟨y, kb⟩ := p
  simp only at hl hv hq; subst hl
  show env'.lookup? y = _
  rw [bindParamList_agree hb y hq]; exact hv

/-- The literal facts `foldCasesCode` keeps for a join-point body. -/
theorem litK_jp {kenv : KnownEnv} {env : VarEnv} {h : Heap} (hK : KValid kenv env h) (ps : List Param) :
    LitK ((ps.foldl (fun acc p => eraseKnown acc p.id) kenv).filter fun (_, kb) =>
      match kb with | .lit _ => true | .ctor .. => false) env ps := by
  intro p hp
  obtain ⟨hm, hc⟩ := List.mem_filter.mp hp
  rw [show ps.foldl (fun acc p => eraseKnown acc p.id) kenv = (ps.map (·.id)).foldl eraseKnown kenv
    from (List.foldl_map ..).symm] at hm
  obtain ⟨hm', hx⟩ := mem_foldl_eraseKnown hm
  obtain ⟨y, kb⟩ := p
  cases kb with
  | lit l =>
    refine ⟨⟨l, rfl, hK _ hm'⟩, fun q hq e => hx q.id (List.mem_map_of_mem hq) ?_⟩
    simp [factVars, e]
  | ctor _ _ _ => simp at hc

end LeanNative.Proofs.Passes.InlineFold
