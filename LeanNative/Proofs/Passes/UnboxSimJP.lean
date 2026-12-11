import LeanNative.Proofs.Passes.UnboxCases
import LeanNative.Proofs.Passes.HeapRenameObs
import LeanNative.Proofs.Passes.ValNormPost

/-!
# UnboxScalarTuple: join points and the simulation invariant (`LeanNative.Proofs.Passes.UnboxSimJP`)

`UJPRel ρ eR eO`: the optimized closure body is `unboxCode uB` of the reference body, for an
`UnboxEnv` `uB` with no local tuples whose boxed-scalar facts hold in the reference capture and
mention no parameter; the captured environments are related by `ρ` outside a dead set the
optimized body never reads. `SimInv` bundles the invariant of the simulation and `SimGoal` its
conclusion.
-/

namespace LeanNative.Proofs.Passes.UnboxSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm

mutual
/-- A reference join point and its unboxed copy. -/
def UJPRel (ρ : AMap) : JPEntry → JPEntry → Prop
  | .mk i ps cR cjR bR, .mk i' ps' cO cjO bO =>
    i = i' ∧ ps = ps' ∧ UJpsRel ρ cjR cjO ∧
    ∃ D uB, EnvRel ρ D cR cO ∧
      (∀ x ∈ D, (!(ps.map (·.id)).contains x) = true → bO.usesVar x = false) ∧
      bO = unboxCode uB bR ∧ uB.localTuples = [] ∧
      ∀ f ∈ uB.boxedScalars, BoxFact cR f ∧ (ps.map (·.id)).contains f.1 = false ∧
        (ps.map (·.id)).contains f.2.2 = false

/-- Pointwise `UJPRel`. -/
def UJpsRel (ρ : AMap) : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | a :: r, b :: s => UJPRel ρ a b ∧ UJpsRel ρ r s
  | _, _ => False
end

mutual
theorem ujpRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') : ∀ {a b : JPEntry}, UJPRel ρ a b → UJPRel ρ' a b
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [UJPRel] at h ⊢
    obtain ⟨h1, h2, h3, D, uB, hE, hU, hb, hl, hf⟩ := h
    exact ⟨h1, h2, ujpsRel_mono he h3, D, uB, envRel_mono he (fun _ hm => hm) hE, hU, hb, hl, hf⟩

theorem ujpsRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') :
    ∀ {l1 l2 : List JPEntry}, UJpsRel ρ l1 l2 → UJpsRel ρ' l1 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨ujpRel_mono he h.1, ujpsRel_mono he h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

theorem ujpRel_id {ρ : AMap} : ∀ {a b : JPEntry}, UJPRel ρ a b → a.id = b.id
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by simp only [UJPRel] at h; simp [JPEntry.id, h.1]

theorem ujpsRel_filter {ρ : AMap} (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry}, UJpsRel ρ l1 l2 →
      UJpsRel ρ (l1.filter (fun e => e.id != id)) (l2.filter (fun e => e.id != id))
  | [], [], _ => trivial
  | a :: r, b :: s, h => by
    have hid := ujpRel_id h.1
    simp only [List.filter_cons, hid]
    split
    · exact ⟨h.1, ujpsRel_filter id h.2⟩
    · exact ujpsRel_filter id h.2
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem ujpsRel_find {ρ : AMap} (id : JoinPointId) :
    ∀ {l1 l2 : List JPEntry} {e1 : JPEntry}, UJpsRel ρ l1 l2 →
      l1.find? (fun e => e.id == id) = some e1 →
      ∃ e2, l2.find? (fun e => e.id == id) = some e2 ∧ UJPRel ρ e1 e2
  | [], _, _, _, h => by simp at h
  | a :: r, b :: s, e1, hR, h => by
    have hid := ujpRel_id hR.1
    rw [List.find?_cons] at h
    rw [List.find?_cons, ← hid]
    split at h
    · cases h; exact ⟨b, rfl, hR.1⟩
    · exact ujpsRel_find id hR.2 h
  | _ :: _, [], _, hR, _ => hR.elim

mutual
/-- The optimized join points are related to themselves by the identity below `N`. -/
theorem ujpRel_self {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {e1 e2 : JPEntry}, UJPRel ρ e1 e2 → RJPRel (idBelow N) e2 e2
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [UJPRel] at h
    simp only [RJPRel]
    obtain ⟨-, rfl, hJ, D, -, hE, hU, -⟩ := h
    exact ⟨trivial, trivial, trivial, ujpsRel_self hb hJ, D, envRel_bound_self hb hE, hU⟩

theorem ujpsRel_self {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {l1 l2 : List JPEntry}, UJpsRel ρ l1 l2 → RJpsRel (idBelow N) l2 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨ujpRel_self hb h.1, ujpsRel_self hb h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

/-! ## Invariant and goal -/

/-- The simulation invariant between a reference state and an optimized state about to run
    `unboxCode u c`. -/
def SimInv (n₀ : Nat) (ρ : AMap) (D : List VarId) (u : UnboxEnv) (c : Code)
    (envR : VarEnv) (jpsR : JPEnv) (hR : Heap) (envO : VarEnv) (jpsO : JPEnv) (hO : Heap) : Prop :=
  HeapRel n₀ ρ hR hO ∧ EnvRel ρ D envR envO ∧ (∀ x ∈ D, (unboxCode u c).usesVar x = false) ∧
    UFacts u envR hR ∧ UJpsRel ρ jpsR jpsO ∧ EnvNorm envO ∧ HeapNorm hO ∧
    JpsNorm jpsO

/-- The simulation conclusion for a reference derivation. -/
def SimGoal (n₀ : Nat) (progO : ProgEnv) (envR : VarEnv) (jpsR : JPEnv) (hR : Heap) (c : Code)
    (Q : Val → Heap → Prop) : Prop :=
  ∀ (u : UnboxEnv) (ρ : AMap) (D : List VarId) (envO : VarEnv) (jpsO : JPEnv) (hO : Heap),
    SimInv n₀ ρ D u c envR jpsR hR envO jpsO hO →
    OmniEval progO envO jpsO hO (unboxCode u c) (Lift n₀ ρ Q)

end LeanNative.Proofs.Passes.UnboxSim
