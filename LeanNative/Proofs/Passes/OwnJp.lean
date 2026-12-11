import LeanNative.Proofs.Passes.OwnCases7

/-!
# The `jp` case of `perceus_osim` (`LeanNative.Proofs.Passes.OwnJp`)

A join point records its closure; the static entry `(id, needOf S rel, ps, rel)` and the closure
are related by `OJPRel` with the defining state as `Sd`. Join-point lists are related pointwise,
so filtering and lookup by id stay aligned (`ojps_filter`, `ojps_find`).
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusSim

theorem ojpRel_ids {sig : Sig} {rt : Bool} {ρ : AMap} {S : OSt} {env : VarEnv} {B : OSt} {je : JEnt} :
    ∀ {eR eO : JPEntry}, OJPRel sig rt ρ S env B je eR eO → eR.id = je.1 ∧ eO.id = je.1
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [OJPRel] at h
    exact ⟨h.1, h.2.1⟩

theorem ojps_filter {sig : Sig} {rt : Bool} {ρ : AMap} {S : OSt} {env : VarEnv} {B : OSt} (id : JoinPointId) :
    ∀ {J : List JEnt} {l1 l2 : List JPEntry}, OJpsRel sig rt ρ S env B J l1 l2 →
      OJpsRel sig rt ρ S env B (J.filter (·.1 != id)) (l1.filter (fun e => e.id != id))
        (l2.filter (fun e => e.id != id))
  | [], [], [], _ => trivial
  | je :: J, eR :: r, eO :: s, ⟨h1, h2⟩ => by
    obtain ⟨e1, e2⟩ := ojpRel_ids h1
    simp only [List.filter_cons, e1, e2]
    split
    · exact ⟨h1, ojps_filter id h2⟩
    · exact ojps_filter id h2
  | [], [], _ :: _, h => h.elim
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim

theorem ojps_find {sig : Sig} {rt : Bool} {ρ : AMap} {S : OSt} {env : VarEnv} {B : OSt} (id : JoinPointId) :
    ∀ {J : List JEnt} {l1 l2 : List JPEntry}, OJpsRel sig rt ρ S env B J l1 l2 →
      ∀ {eR : JPEntry}, l1.find? (fun e => e.id == id) = some eR →
      ∃ je eO, J.find? (·.1 == id) = some je ∧ l2.find? (fun e => e.id == id) = some eO ∧
        OJPRel sig rt ρ S env B je eR eO
  | [], [], [], _, _, hf => by simp at hf
  | je :: J, eR' :: r, eO :: s, ⟨h1, h2⟩, eR, hf => by
    obtain ⟨e1, e2⟩ := ojpRel_ids h1
    simp only [List.find?_cons, e1] at hf
    cases hc : (je.1 == id)
    · simp only [hc] at hf
      obtain ⟨je', eO', a, b, c⟩ := ojps_find id h2 hf
      exact ⟨je', eO', by simp [hc, a], by simp only [List.find?_cons, e2, hc]; exact b, c⟩
    · simp only [hc, Option.some.injEq] at hf
      subst hf
      exact ⟨je, eO, by simp [hc], by simp [e2, hc], h1⟩
  | [], [], _ :: _, h, _, _ => h.elim
  | [], _ :: _, _, h, _, _ => h.elim
  | _ :: _, [], _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], h, _, _ => h.elim

theorem jsInR_filter {ρ : AMap} (id : JoinPointId) :
    ∀ {l : List JPEntry}, JsInR ρ l → JsInR ρ (l.filter (fun e => e.id != id))
  | [], _ => by simp [JsInR]
  | e :: r, h => by
    simp only [JsInR] at h
    simp only [List.filter_cons]
    split
    · exact ⟨h.1, jsInR_filter id h.2⟩
    · exact jsInR_filter id h.2

theorem jsInR_find {ρ : AMap} {p : JPEntry → Bool} :
    ∀ {l : List JPEntry} {e : JPEntry}, JsInR ρ l → l.find? p = some e → JInR ρ e
  | [], _, _, hf => by simp at hf
  | e' :: r, e, h, hf => by
    simp only [JsInR] at h
    simp only [List.find?_cons] at hf
    split at hf
    · cases hf; exact h.1
    · exact jsInR_find h.2 hf

theorem older_jp (S : OSt) (J' : List JEnt) : Older S (S.1, S.2.1, J') :=
  ⟨⟨[], rfl⟩, [], S.2.1, rfl, shp_refl _⟩

/-- The join-point list of the static state is not read by the relation's usability side. -/
theorem ojps_jpst {sig : Sig} {rt : Bool} {ρ : AMap} {S : OSt} {env : VarEnv} {B B' : OSt} {J : List JEnt}
    {l1 l2 : List JPEntry} (J' : List JEnt) (hBB : Older B B') (h : OJpsRel sig rt ρ S env B J l1 l2) :
    OJpsRel sig rt ρ (S.1, S.2.1, J') env B' J l1 l2 :=
  ojps_transfer (S := S) (S' := (S.1, S.2.1, J')) hBB (fun _ _ => rfl) (fun _ _ hu => hu) (fun _ _ _ _ _ _ h => h) h

theorem osim_jp {progO : ProgEnv} {sig : Sig} {rt : Bool} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {id : JoinPointId} {ps : List Param} {body k : Code} {Q : Val → Heap → Prop} (hdb : decOK body = true)
    (ih : OMotive progO sig rt env (JPEntry.mk id ps env jps body :: jps.filter (fun e => e.id != id)) h k Q) :
    OMotive progO sig rt env jps h (.jp id ps body k) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr hd H hE hIR hJR hJ hS
  simp only [okCode, Bool.and_eq_true] at hS
  obtain ⟨hb, hk⟩ := hS
  split at hb
  · rename_i Sb hsb
    refine .jp (ih (S := (S.1, S.2.1, (id, needOf S (relevant S body), ps, relevant S body) ::
      S.2.2.filter (·.1 != id))) hF hP h0 hr hd H hE hIR ⟨⟨hIR, hJR⟩, jsInR_filter id hJR⟩ ⟨?_, ?_⟩ hk)
    · refine ⟨rfl, rfl, rfl, rfl, S, _, rfl, rfl, ⟨Sb, hsb, hb⟩, hdb, rfl, hF.1, older_jp S _,
        fun _ _ _ => rfl, fun x hx => ⟨hF.2.2.2.1 x hx, ?_⟩, fun x _ _ hu => hE x (not_dead_of_usable hu),
        ojps_jpst _ (older_refl S) hJ⟩
      have := hE x (not_dead_of_unbound hx)
      rw [hF.2.2.2.1 x hx] at this
      revert this
      cases envO.lookup? x
      · exact fun _ => rfl
      · exact fun h => h.elim
    · exact ojps_jpst _ (older_jp S _) (ojps_filter id hJ)
  · cases hb

end LeanNative.Proofs.Passes.Own
