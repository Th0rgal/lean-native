import LeanNative.Proofs.Passes.UnboxLookup

/-!
# UnboxScalarTuple: case analysis lemmas (`LeanNative.Proofs.Passes.UnboxCases`)

`unboxCode_letOp`: the five shapes of `unboxCode` on `letOp` (box, unbox-of-box, `projObj` and
`projScalar` of a local tuple, and the generic case). `matchCases_rel_agree`: `matchCases_rel`
plus the fact that the reference environment only changes on the chosen alternative's
binders. Also `unboxAltList` as a renaming-compatible list of alternatives and the
`runModule` lookup lemmas.
-/

namespace LeanNative.Proofs.Passes.UnboxSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

def LetOpCase (u : UnboxEnv) (dst : VarId) (ty : LNIRType) (op : PrimOp) (args : List VarId) (k : Code)
    (r : Code) : Prop :=
  (∃ s src, ty = .obj ∧ op = .box s ∧ args = [src] ∧ s.bits ≤ 32 ∧
    r = (if !(unboxCode (u.bindBox dst s src) k).usesVar dst then unboxCode (u.bindBox dst s src) k
      else .letOp dst .obj (.box s) [src] (unboxCode (u.bindBox dst s src) k))) ∨
  (∃ s src raw, ty = .scalar s ∧ op = .unbox s ∧ args = [src] ∧ s.bits ≤ 32 ∧
    u.lookupBox? src s = some raw ∧ r = .letOp dst (.scalar s) .copy [raw] (unboxCode (u.erase dst) k)) ∨
  (∃ idx src fv, ty = .obj ∧ op = .projObj idx ∧ args = [src] ∧ u.lookupObjField? src idx = some fv ∧
    r = .letOp dst .obj .copy [fv] (unboxCode (u.erase dst) k)) ∨
  (∃ s off src fv, ty = .scalar s ∧ op = .projScalar off s ∧ args = [src] ∧
    u.lookupScalarField? src off s = some fv ∧
    r = .letOp dst (.scalar s) .copy [fv] (unboxCode (u.erase dst) k)) ∨
  r = .letOp dst ty op args (unboxCode (u.erase dst) k)

theorem unboxCode_letOp (u : UnboxEnv) (dst : VarId) (ty : LNIRType) (op : PrimOp) (args : List VarId)
    (k : Code) : LetOpCase u dst ty op args k (unboxCode u (.letOp dst ty op args k)) := by
  unfold LetOpCase
  generalize hr : unboxCode u (.letOp dst ty op args k) = r
  unfold unboxCode at hr
  split at hr
  all_goals (rename_i heq; cases heq)
  · -- box
    split at hr
    · exact .inl ⟨_, _, rfl, rfl, rfl, by assumption, hr.symm⟩
    · exact .inr (.inr (.inr (.inr hr.symm)))
  · -- unbox
    split at hr
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have e : _ = _ := sty_eq_of_beq hc.1
      subst e
      split at hr
      · exact .inr (.inl ⟨_, _, _, rfl, rfl, rfl, hc.2, by assumption, hr.symm⟩)
      · exact .inr (.inr (.inr (.inr hr.symm)))
    · exact .inr (.inr (.inr (.inr hr.symm)))
  · split at hr
    · exact .inr (.inr (.inl ⟨_, _, _, rfl, rfl, rfl, by assumption, hr.symm⟩))
    · exact .inr (.inr (.inr (.inr hr.symm)))
  · split at hr
    · rename_i hc
      have e : _ = _ := sty_eq_of_beq hc
      subst e
      split at hr
      · exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, rfl, by assumption, hr.symm⟩)))
      · exact .inr (.inr (.inr (.inr hr.symm)))
    · exact .inr (.inr (.inr (.inr hr.symm)))
  · exact .inr (.inr (.inr (.inr hr.symm)))

/-! ## Environment lookups after binding -/

theorem lookup_foldl_bind_notin {y : VarId} :
    ∀ {xs : List VarId} {vs : List Val} {env : VarEnv}, xs.contains y = false →
      ((xs.zip vs).foldl (fun e (x, v) => e.bind x v) env).lookup? y = env.lookup? y
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | x :: xs, v :: vs, env, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    simp only [List.zip_cons_cons, List.foldl_cons]
    rw [lookup_foldl_bind_notin h.2, lookup_bind]
    simp [h.1]

theorem bindParamList_lookup_notin {y : VarId} :
    ∀ {ps : List Param} {vs : List Val} {env env' : VarEnv}, bindParamList ps vs env = some env' →
      (ps.map (·.id)).contains y = false → env'.lookup? y = env.lookup? y
  | [], [], _, _, hb, _ => by simp [bindParamList] at hb; subst hb; rfl
  | p :: ps, v :: vs, env, env', hb, h => by
    simp only [bindParamList] at hb
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      ne_eq] at h
    rw [bindParamList_lookup_notin hb h.2, lookup_bind]
    simp [h.1]
  | [], _ :: _, _, _, hb, _ => by simp [bindParamList] at hb
  | _ :: _, [], _, _, hb, _ => by simp [bindParamList] at hb

/-! ## `matchCases` with reference-side agreement -/

theorem matchCases_rel_agree {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO)
    {D : List VarId} {envR envO : VarEnv} (hE : EnvRel ρ D envR envO) {sR sO : Val}
    (hs : ValRel ρ sR sO) (P : Alt Code → Alt Code → Prop) (Qd : Code → Code → Prop) :
    ∀ {alts alts' : List (Alt Code)} {dR dO : Option Code} {envR' : VarEnv} {br : Code},
      AltsRel P alts alts' → (∀ c, dR = some c → ∃ c', dO = some c' ∧ Qd c c') →
      matchCases sR hR envR alts dR = some (envR', br) →
      ∃ envO' br', matchCases sO hO envO alts' dO = some (envO', br') ∧
        ((∃ a a', SamePat a a' ∧ P a a' ∧ br = altBody a ∧ br' = altBody a' ∧
            EnvRel ρ (D.filter fun x => !(altBinders a).contains x) envR' envO' ∧
            ∀ y, (altBinders a).contains y = false → envR'.lookup? y = envR.lookup? y) ∨
          (Qd br br' ∧ EnvRel ρ D envR' envO' ∧ envR' = envR))
  | [], [], dR, dO, envR', br, _, hd, hM => by
    cases dR with
    | none => simp [matchCases] at hM
    | some c =>
      simp only [matchCases, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      obtain ⟨c', rfl, hq⟩ := hd c rfl
      exact ⟨envO, c', rfl, .inr ⟨hq, hE, rfl⟩⟩
  | .litAlt l body :: rest, .litAlt l' body' :: rest', dR, dO, envR', br, hA, hd, hM => by
    obtain ⟨rfl, hP, hR'⟩ := hA
    have heq : (evalLit l.normalized == sO) = (evalLit l.normalized == sR) := by
      rcases valRel_cases hs with ⟨a, b, rfl, rfl, -⟩ | ⟨rfl, -⟩
      · cases l.normalized <;> rfl
      · rfl
    simp only [matchCases] at hM ⊢
    rw [heq]
    split
    · rename_i hc
      simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      refine ⟨envO, body', rfl, .inl ⟨.litAlt l body, .litAlt l body', rfl, hP, rfl, rfl, ?_,
        fun _ _ => rfl⟩⟩
      simpa [altBinders, filter_nil_contains, filter_true'] using hE
    · rename_i hc
      simp only [hc] at hM
      exact matchCases_rel_agree H hE hs P Qd hR' hd hM
  | .ctorAlt tag ob sb body :: rest, .ctorAlt tag' ob' sb' body' :: rest', dR, dO, envR', br, hA, hd,
      hM => by
    obtain ⟨⟨rfl, rfl, rfl⟩, hP, hR'⟩ := hA
    have hemp : ∀ (h1 : ob.isEmpty = true) (h2 : sb.isEmpty = true),
        EnvRel ρ (D.filter fun x => !(altBinders (.ctorAlt tag ob sb body)).contains x) envR envO := by
      intro h1 h2
      simp only [List.isEmpty_iff] at h1 h2
      subst h1; subst h2
      simpa [altBinders, filter_nil_contains, filter_true'] using hE
    rcases valRel_cases hs with ⟨a, b, rfl, rfl, hab⟩ | ⟨hso, hnp⟩
    · simp only [matchCases] at hM ⊢
      cases hl : hR.lookup? a with
      | none => rw [hl] at hM; cases hM
      | some o =>
        rw [hl] at hM
        obtain ⟨o', ho', hrc, htag, hsc, hobjs⟩ := lookup_rel H hab hl
        rw [ho']
        simp only [htag, hsc, valsRel_length hobjs]
        by_cases ht : (o.tag == tag) = true
        · by_cases he : (ob.isEmpty && sb.isEmpty) = true
          · simp only [ht, he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM ⊢
            obtain ⟨rfl, rfl⟩ := hM
            simp only [Bool.and_eq_true] at he
            exact ⟨envO, body', ⟨rfl, rfl⟩, .inl ⟨.ctorAlt tag ob sb body, .ctorAlt tag ob sb body',
              ⟨rfl, rfl, rfl⟩, hP, rfl, rfl, hemp he.1 he.2, fun _ _ => rfl⟩⟩
          · by_cases h2 : (ob.length == o.objs.length && sb.map Prod.snd == o.scalars.map Prod.fst) = true
            · simp only [ht, he, h2, ↓reduceIte] at hM ⊢
              obtain ⟨rfl, rfl⟩ := hM
              refine ⟨_, body', rfl, .inl ⟨.ctorAlt tag ob sb body, .ctorAlt tag ob sb body',
                ⟨rfl, rfl, rfl⟩, hP, rfl, rfl, ?_, ?_⟩⟩
              · simp only [Bool.and_eq_true, beq_iff_eq] at h2
                have h2l := length_eq_of_beq h2.2
                have hrel := foldl_bind_rel (D := D.filter fun y => !ob.contains y)
                  (xs := sb.map Prod.fst) (valsRel_refl_words ρ o.scalars)
                  (by simpa using h2l)
                  (foldl_bind_rel hobjs h2.1 hE)
                refine envRel_mono (aext_refl ρ) (fun y hy => ?_) hrel
                obtain ⟨h3, h4⟩ := List.mem_filter.mp hy
                obtain ⟨h5, h6⟩ := List.mem_filter.mp h3
                exact List.mem_filter.mpr ⟨h5, by simp_all [altBinders]⟩
              · intro y hy
                simp only [altBinders, List.contains_append, Bool.or_eq_false_iff] at hy
                rw [lookup_foldl_bind_notin hy.2, lookup_foldl_bind_notin hy.1]
            · simp only [ht, he, h2, ↓reduceIte] at hM
              cases hM
        · simp only [ht] at hM ⊢
          exact matchCases_rel_agree H hE hs P Qd hR' hd hM
    · rw [hso] at hs ⊢
      cases sR with
      | ptr a => exact absurd rfl (hnp a)
      | imm t =>
        simp only [matchCases] at hM ⊢
        split
        · rename_i h1
          simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM
          obtain ⟨rfl, rfl⟩ := hM
          simp only [Bool.and_eq_true] at h1
          exact ⟨envO, body', rfl, .inl ⟨.ctorAlt tag ob sb body, .ctorAlt tag ob sb body',
            ⟨rfl, rfl, rfl⟩, hP, rfl, rfl, hemp h1.1.2 h1.2, fun _ _ => rfl⟩⟩
        · rename_i h1
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hM
          exact matchCases_rel_agree H hE hs P Qd hR' hd hM
      | word _ _ => simp [matchCases] at hM
      | unit => simp [matchCases] at hM
  | [], _ :: _, _, _, _, _, hA, _, _ => hA.elim
  | _ :: _, [], _, _, _, _, hA, _, _ => hA.elim
  | .litAlt _ _ :: _, .ctorAlt _ _ _ _ :: _, _, _, _, _, hA, _, _ => hA.1.elim
  | .ctorAlt _ _ _ _ :: _, .litAlt _ _ :: _, _, _, _, _, hA, _, _ => hA.1.elim

/-! ## Alternatives -/

theorem unboxAltList_eq (u : UnboxEnv) : ∀ l, unboxAltList u l = l.map (unboxAlt u)
  | [] => by simp [unboxAltList]
  | a :: r => by simp [unboxAltList, unboxAltList_eq u r]

theorem samePat_unboxAlt (u : UnboxEnv) : ∀ a : Alt Code, SamePat a (unboxAlt u a)
  | .ctorAlt _ _ _ _ => ⟨rfl, rfl, rfl⟩
  | .litAlt _ _ => rfl

theorem altBody_unboxAlt (u : UnboxEnv) : ∀ a : Alt Code,
    altBody (unboxAlt u a) = unboxCode ((altBinders a).foldl UnboxEnv.erase u) (altBody a)
  | .ctorAlt _ _ _ _ => rfl
  | .litAlt _ _ => rfl

theorem altsRel_unbox (u : UnboxEnv) (L : List (Alt Code)) :
    ∀ l : List (Alt Code), (∀ a ∈ l, unboxAlt u a ∈ L) →
      AltsRel (fun a a' => a' = unboxAlt u a ∧ a' ∈ L) l (unboxAltList u l)
  | [], _ => trivial
  | a :: r, h => ⟨samePat_unboxAlt u a, ⟨rfl, h a List.mem_cons_self⟩,
      altsRel_unbox u L r (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

/-! ## Declarations -/

theorem find_runDecl {decls : List Decl} {fn : String} {d : Decl}
    (h : decls.find? (·.name == fn) = some d) :
    (decls.map runDecl).find? (·.name == fn) = some (runDecl d) := by
  rw [List.find?_map]
  have : ((·.name == fn) ∘ runDecl) = (·.name == fn) := rfl
  rw [this, h]; rfl

theorem find_runDecl_none {decls : List Decl} {fn : String}
    (h : decls.find? (·.name == fn) = none) : (decls.map runDecl).find? (·.name == fn) = none := by
  rw [List.find?_map]
  have : ((·.name == fn) ∘ runDecl) = (·.name == fn) := rfl
  rw [this, h]; rfl

end LeanNative.Proofs.Passes.UnboxSim
