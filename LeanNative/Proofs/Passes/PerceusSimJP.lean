import LeanNative.Proofs.Passes.HeapRenameObs
import LeanNative.Proofs.Passes.PerceusFrag

/-!
# Join points and alternatives for the Perceus simulation (`LeanNative.Proofs.Passes.PerceusSimJP`)

`PJPRel ρ e1 e2`: the optimized join point has the same id and parameters, a captured
environment related by `ρ`, related captured join points, and body `perceusCode ov b` for the
reference body `b` and some `objVars` `ov` on which `b` is `FusionFree` (`siteCode noFuseSite`).
`pjpsRel_self` turns it into the self-relation `RJpsRel (idBelow N)` that `omniEval_rename`
needs for borrow cancellation. The alternative lemmas describe `perceusAltList`.
-/

namespace LeanNative.Proofs.Passes.PerceusSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusFrag

mutual
/-- A join point and its Perceus-transformed copy. -/
def PJPRel (ρ : AMap) : JPEntry → JPEntry → Prop
  | .mk i ps capR cjR bR, .mk i' ps' capO cjO bO =>
    i = i' ∧ ps = ps' ∧ PJpsRel ρ cjR cjO ∧ EnvRel ρ [] capR capO ∧
      ∃ ov, bO = perceusCode ov bR ∧ siteCode noFuseSite ov bR = true

/-- Pointwise `PJPRel`. -/
def PJpsRel (ρ : AMap) : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | a :: r, b :: s => PJPRel ρ a b ∧ PJpsRel ρ r s
  | _, _ => False
end

mutual
theorem pjpRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') : ∀ {a b : JPEntry}, PJPRel ρ a b → PJPRel ρ' a b
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [PJPRel] at h ⊢
    obtain ⟨h1, h2, hJ, hE, hb⟩ := h
    exact ⟨h1, h2, pjpsRel_mono he hJ, envRel_mono he (fun _ hm => hm) hE, hb⟩

theorem pjpsRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') :
    ∀ {l1 l2 : List JPEntry}, PJpsRel ρ l1 l2 → PJpsRel ρ' l1 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨pjpRel_mono he h.1, pjpsRel_mono he h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

theorem pjpRel_id {ρ : AMap} : ∀ {a b : JPEntry}, PJPRel ρ a b → a.id = b.id
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by simp only [PJPRel] at h; simp [JPEntry.id, h.1]

theorem pjpsRel_filter {ρ : AMap} (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry}, PJpsRel ρ l1 l2 →
      PJpsRel ρ (l1.filter (fun e => e.id != id)) (l2.filter (fun e => e.id != id))
  | [], [], _ => trivial
  | a :: r, b :: s, h => by
    have hid := pjpRel_id h.1
    simp only [List.filter_cons, hid]
    split
    · exact ⟨h.1, pjpsRel_filter id h.2⟩
    · exact pjpsRel_filter id h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem pjpsRel_find {ρ : AMap} (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry} {e1 : JPEntry}, PJpsRel ρ l1 l2 →
      l1.find? (fun e => e.id == id) = some e1 →
      ∃ e2, l2.find? (fun e => e.id == id) = some e2 ∧ PJPRel ρ e1 e2
  | [], _, _, _, h => by simp at h
  | a :: r, b :: s, e1, hR, h => by
    have hid := pjpRel_id hR.1
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← hid]
    split at h
    · cases h; exact ⟨b, rfl, hR.1⟩
    · exact pjpsRel_find id hR.2 h
  | _ :: _, [], _, hR, _ => hR.elim

mutual
theorem pjpRel_self {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {e1 e2 : JPEntry}, PJPRel ρ e1 e2 → RJPRel (idBelow N) e2 e2
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [PJPRel] at h
    simp only [RJPRel]
    obtain ⟨-, -, hJ, hE, -⟩ := h
    exact ⟨trivial, trivial, trivial, pjpsRel_self hb hJ, [], envRel_bound_self hb hE,
      fun _ hm => absurd hm List.not_mem_nil⟩

theorem pjpsRel_self {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {l1 l2 : List JPEntry}, PJpsRel ρ l1 l2 → RJpsRel (idBelow N) l2 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨pjpRel_self hb h.1, pjpsRel_self hb h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

/-! ## Alternatives -/

/-- The `objVars` with which `perceusAlt` transforms an alternative's body. -/
def altOv (ov : List VarId) : Alt Code → List VarId
  | .ctorAlt _ ob sb _ =>
    sb.foldl (fun acc (v, s) => setVarType acc v (.scalar s))
      (ob.foldl (fun acc v => setVarType acc v .obj) ov)
  | .litAlt _ _ => ov

theorem samePat_perceusAlt (ov : List VarId) : ∀ a : Alt Code, SamePat a (perceusAlt ov a)
  | .ctorAlt _ _ _ _ => ⟨rfl, rfl, rfl⟩
  | .litAlt _ _ => rfl

theorem altBody_perceusAlt (ov : List VarId) :
    ∀ a : Alt Code, altBody (perceusAlt ov a) = perceusCode (altOv ov a) (altBody a)
  | .ctorAlt _ _ _ _ => rfl
  | .litAlt _ _ => rfl

theorem perceusAltList_eq (ov : List VarId) :
    ∀ alts : List (Alt Code), perceusAltList ov alts = alts.map (perceusAlt ov)
  | [] => rfl
  | a :: r => by simp only [perceusAltList, List.map_cons, perceusAltList_eq ov r]

theorem altsRel_perceus (ov : List VarId) :
    ∀ alts : List (Alt Code),
      AltsRel (fun a a' => a' = perceusAlt ov a ∧ a ∈ alts) alts (perceusAltList ov alts) := by
  intro alts
  suffices h : ∀ l : List (Alt Code), (∀ a ∈ l, a ∈ alts) →
      AltsRel (fun a a' => a' = perceusAlt ov a ∧ a ∈ alts) l (perceusAltList ov l) from
    h alts (fun _ ha => ha)
  intro l
  induction l with
  | nil => intro _; trivial
  | cons a r ih =>
    intro hm
    exact ⟨samePat_perceusAlt ov a, ⟨rfl, hm a List.mem_cons_self⟩,
      ih (fun b hb => hm b (List.mem_cons_of_mem _ hb))⟩

theorem siteAltList_mem {site : List VarId → VarId → Nat → Code → Bool} {ov : List VarId} :
    ∀ {alts : List (Alt Code)} {a : Alt Code}, siteAltList site ov alts = true → a ∈ alts →
      siteCode site (altOv ov a) (altBody a) = true
  | [], _, _, hm => by simp at hm
  | b :: r, a, h, hm => by
    simp only [siteAltList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · cases a with
      | ctorAlt _ _ _ _ => exact h.1
      | litAlt _ _ => exact h.1
    · exact siteAltList_mem h.2 hm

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

end LeanNative.Proofs.Passes.PerceusSim
