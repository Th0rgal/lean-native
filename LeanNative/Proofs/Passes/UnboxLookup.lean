import LeanNative.Proofs.Passes.UnboxFacts
import LeanNative.Proofs.Passes.ValNorm

/-!
# UnboxScalarTuple: what `UnboxEnv` lookups guarantee (`LeanNative.Proofs.Passes.UnboxLookup`)

Under `UFacts`, a hit of `lookupBox?`, `lookupObjField?` or `lookupScalarField?` names a
variable holding exactly what the reference `unbox`/`projObj`/`projScalar` would read
(`lookupBox_fact`, `lookupObjField_fact`, `lookupScalarField_fact`). Also the heap-cell
lemmas for `reuse` (`heapReuse_cell`) and `rcInc` (`heapRcInc_keep`).
-/

namespace LeanNative.Proofs.Passes.UnboxSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename

theorem lookupBox_fact {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h)
    {b raw : VarId} {s : ScalarTy} (hl : u.lookupBox? b s = some raw) :
    s.bits ≤ 32 ∧ ∃ a, env.lookup? raw = some (.word s a) ∧ env.lookup? b = some (.imm (s.clamp a).toNat) := by
  unfold UnboxEnv.lookupBox? at hl
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hmem := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  obtain ⟨b', s', src⟩ := f
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, hs⟩ := hp
  have hs := sty_eq_of_beq hs
  subst hs
  exact hF.1 _ hmem

theorem mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β} {i : Nat} {x : α}, xs.mapM f = some ys → xs[i]? = some x →
      ∃ y, f x = some y ∧ ys[i]? = some y
  | [], _, _, _, _, hx => by simp at hx
  | x0 :: xs, ys, i, x, hm, hx => by
    simp only [List.mapM_cons] at hm
    cases h0 : f x0 with
    | none => simp [h0] at hm
    | some y0 =>
      cases hr : xs.mapM f with
      | none => simp [h0, hr] at hm
      | some ys' =>
        simp [h0, hr] at hm
        subst hm
        cases i with
        | zero => simp at hx; subst hx; exact ⟨y0, h0, rfl⟩
        | succ i => simpa using mapM_getElem? hr (by simpa using hx)

theorem find_tuple {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h) {t : VarId}
    {f : VarId × Nat × List VarId × List (VarId × ScalarTy)}
    (hf : u.localTuples.find? (fun (id, _, _, _) => id == t) = some f) :
    f.1 = t ∧ TupleFact env h f := by
  have hmem := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  obtain ⟨t', tag, objs, scs⟩ := f
  simp only [beq_iff_eq] at hp
  exact ⟨hp, hF.2 _ hmem⟩

theorem lookupObjField_fact {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h)
    {t fv : VarId} {idx : Nat} (hl : u.lookupObjField? t idx = some fv) :
    ∃ a o v, env.lookup? t = some (.ptr a) ∧ h.lookup? a = some o ∧ o.objs[idx]? = some v ∧
      env.lookup? fv = some v ∧ valWellFormed h v = true := by
  unfold UnboxEnv.lookupObjField? at hl
  cases hf : u.localTuples.find? (fun (id, _, _, _) => id == t) with
  | none => simp [hf] at hl
  | some f =>
    obtain ⟨t', tag, objs, scs⟩ := f
    simp only [hf] at hl
    obtain ⟨rfl, a, o, ht, ho, -, hobjs, hwf, -⟩ := find_tuple hF hf
    obtain ⟨v, hv, hov⟩ := mapM_getElem? hobjs hl
    exact ⟨a, o, v, ht, ho, hov, hv, hwf v (List.mem_of_getElem? hov)⟩

theorem scRead_some {env : VarEnv} {v : VarId} {sS : ScalarTy} {p : ScalarTy × BitVec 64}
    (h0 : scRead env (v, sS) = some p) : ∃ bv, env.lookup? v = some (.word sS bv) ∧ p = (sS, sS.clamp bv) := by
  simp only [scRead, Option.bind_eq_bind] at h0
  cases hv : env.lookup? v with
  | none => simp [hv] at h0
  | some w =>
    rw [hv, Option.bind_some] at h0
    cases w with
    | word s' bv =>
      dsimp only at h0
      by_cases e : (sS == s') = true
      · simp only [e, ↓reduceIte] at h0
        cases h0
        have e' := sty_eq_of_beq e
        subst e'
        exact ⟨bv, rfl, rfl⟩
      · simp [e] at h0
    | ptr _ => cases h0
    | imm _ => cases h0
    | unit => cases h0

theorem mapM_length' {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.length = ys.length
  | [], ys, hm => by simp at hm; subst hm; rfl
  | x :: xs, ys, hm => by
    simp only [List.mapM_cons] at hm
    cases h0 : f x with
    | none => simp [h0] at hm
    | some y =>
      cases hr : xs.mapM f with
      | none => simp [h0, hr] at hm
      | some ys' =>
        simp [h0, hr] at hm; subst hm
        simp [mapM_length' hr]

theorem lookupScalarVar_mirror {env : VarEnv} {s : ScalarTy} :
    ∀ {off : Nat} {scs : List (VarId × ScalarTy)} {sc : List (ScalarTy × BitVec 64)} {fv : VarId},
      lookupScalarVarAtByte? off s scs = some fv → scs.mapM (scRead env) = some sc →
      ∃ bv, env.lookup? fv = some (.word s bv) ∧ lookupScalarAtByte? off s sc = some (s.clamp bv)
  | _, [], _, _, hl, _ => by simp [lookupScalarVarAtByte?] at hl
  | off, (v, sS) :: rest, sc, fv, hl, hm => by
    simp only [List.mapM_cons] at hm
    cases h0 : scRead env (v, sS) with
    | none => simp [h0] at hm
    | some p =>
      cases hr : rest.mapM (scRead env) with
      | none => simp [h0, hr] at hm
      | some sc' =>
        simp [h0, hr] at hm
        subst hm
        obtain ⟨bv, hv, rfl⟩ := scRead_some h0
        cases off with
        | zero =>
          simp only [lookupScalarVarAtByte?] at hl
          by_cases e2 : (sS == s) = true
          · simp only [e2, ↓reduceIte] at hl
            cases hl
            have e3 := sty_eq_of_beq e2; subst e3
            refine ⟨bv, hv, ?_⟩
            simp [lookupScalarAtByte?, sty_beq_self, LeanNative.Proofs.Passes.ValNorm.clamp_clamp]
          · simp [e2] at hl
        | succ k =>
          simp only [lookupScalarVarAtByte?] at hl
          simp only [lookupScalarAtByte?]
          by_cases e2 : k + 1 < sS.byteSize
          · simp [e2] at hl
          · simp only [e2, ↓reduceIte] at hl ⊢
            exact lookupScalarVar_mirror hl hr

theorem lookupScalarField_fact {u : UnboxEnv} {env : VarEnv} {h : Heap} (hF : UFacts u env h)
    {t fv : VarId} {off : Nat} {s : ScalarTy} (hl : u.lookupScalarField? t off s = some fv) :
    ∃ a o bv, env.lookup? t = some (.ptr a) ∧ h.lookup? a = some o ∧ ¬ off < o.objs.length * 8 ∧
      lookupScalarAtByte? (off - o.objs.length * 8) s o.scalars = some (s.clamp bv) ∧
      env.lookup? fv = some (.word s bv) := by
  unfold UnboxEnv.lookupScalarField? at hl
  cases hf : u.localTuples.find? (fun (id, _, _, _) => id == t) with
  | none => simp [hf] at hl
  | some f =>
    obtain ⟨t', tag, objs, scs⟩ := f
    simp only [hf] at hl
    obtain ⟨rfl, a, o, ht, ho, -, hobjs, -, hscs⟩ := find_tuple hF hf
    have hlen : objs.length = o.objs.length := mapM_length' hobjs
    simp only [Option.bind_eq_bind, Option.bind_some] at hl
    rw [hlen] at hl
    by_cases e : off < o.objs.length * 8
    · simp [e] at hl
    · simp only [e, ↓reduceIte] at hl
      obtain ⟨bv, hv, hb⟩ := lookupScalarVar_mirror hl hscs
      exact ⟨a, o, bv, ht, ho, e, hb, hv⟩

/-! ## Heap cells -/

theorem heapRcInc_keep {h h' : Heap} {v : Val} {n : Nat} (hI : heapRcInc h v n = some h') :
    ∀ a o, h.lookup? a = some o → ∃ o', h'.lookup? a = some o' ∧ o'.tag = o.tag ∧
      o'.objs = o.objs ∧ o'.scalars = o.scalars := by
  intro a o ho
  unfold heapRcInc at hI
  by_cases hn : (n == 0) = true
  · simp only [hn, ↓reduceIte] at hI
    split at hI
    · cases hI; exact ⟨o, ho, rfl, rfl, rfl⟩
    · cases hI
  · simp only [hn, Bool.false_eq_true, ↓reduceIte] at hI
    have hn' : n ≠ 0 := fun e => hn (by simp [e])
    split at hI
    · cases hI; exact ⟨o, ho, rfl, rfl, rfl⟩
    · cases hI; exact ⟨o, ho, rfl, rfl, rfl⟩
    · cases hI; exact ⟨o, ho, rfl, rfl, rfl⟩
    · rename_i b
      cases hb : h.lookup? b with
      | none => simp [hb] at hI
      | some ob =>
        simp only [hb, Option.some.injEq] at hI
        subst hI
        by_cases e : b = a
        · subst e
          rw [hb] at ho; cases ho
          exact ⟨_, lookup_writeCell_self _ _ _ (by dsimp only; omega), rfl, rfl, rfl⟩
        · exact ⟨o, by rw [lookup_writeCell_ne _ _ e]; exact ho, rfl, rfl, rfl⟩

theorem heapReuse_cell {h h' : Heap} {slot : Val} {tag : Nat} {objs : List Val}
    {scs : List (ScalarTy × BitVec 64)} {v : Val} (hR : heapReuse h slot tag objs scs = some (v, h')) :
    ∃ a, v = .ptr a ∧ h'.lookup? a = some { rc := 1, tag := tag, objs := objs, scalars := scs } ∧
      ∀ w ∈ objs, valWellFormed h' w = true := by
  unfold heapReuse at hR
  split at hR
  · obtain ⟨e1, e2, e3⟩ := heapAlloc_cell hR; exact ⟨_, e1, e2, e3⟩
  · rename_i a
    cases ho : h.lookup? a with
    | none => simp [ho] at hR
    | some o =>
      simp only [ho, Option.bind_eq_bind, Option.bind_some] at hR
      split at hR
      · cases hD : heapRcDecList h.cells.length (h.eraseCell a) o.objs with
        | none => simp [hD] at hR
        | some hD' =>
          simp only [hD, Option.bind_some] at hR
          split at hR
          · cases hR
          · rename_i hw
            split at hR
            · simp only [Option.some.injEq, Prod.mk.injEq] at hR
              obtain ⟨rfl, rfl⟩ := hR
              refine ⟨a, rfl, lookup_writeCell_self _ _ _ (Nat.le_refl 1), fun w hw' => ?_⟩
              simp only [Bool.not_eq_true', List.all_eq_false, not_exists, not_and] at hw
              exact valWellFormed_writeCell (Nat.le_refl 1) (by simpa using hw w hw')
            · obtain ⟨e1, e2, e3⟩ := heapAlloc_cell hR; exact ⟨_, e1, e2, e3⟩
      · cases hD : heapRcDec h (.ptr a) 1 with
        | none => simp [hD] at hR
        | some hD' =>
          simp only [hD, Option.bind_some] at hR
          obtain ⟨e1, e2, e3⟩ := heapAlloc_cell hR; exact ⟨_, e1, e2, e3⟩
  · cases hR

end LeanNative.Proofs.Passes.UnboxSim
