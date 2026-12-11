import LeanNative.Transform.PerceusReuse

/-!
# Decidable fragments for Perceus reuse fusion (`LeanNative.Proofs.Passes.PerceusFrag`)

`PerceusReuse.perceusCode` fuses `rcDec slot 1 (alloc dst tag objs scalars k)` into
`reuse dst slot tag objs scalars k` when `fuses objVars slot n k'` holds for the transformed
continuation `k'`. Two decidable module predicates follow the pass's own `objVars` threading:

* `SlotUnread m`: at every fused site the code after the fused `rcDec` (the `alloc` and its
  continuation) never mentions `slot` (`Code.usesVar slot k' = false`).
* `FusionFree m`: no site fuses.

`PerceusAliasReject` proves `SlotUnread` is **not** enough for soundness (another variable can
alias `slot`). `PerceusPass` proves module refinement on `FusionFree` modules.
-/

namespace LeanNative.Proofs.Passes.PerceusFrag

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform.PerceusReuse

/-- Does the site `rcDec slot n` before the transformed continuation `k'` fuse? -/
def fuses (objVars : List VarId) (slot : VarId) (n : Nat) : Code → Bool
  | .alloc _ _ objs _ _ => n == 1 && objVars.contains slot && !objs.contains slot
  | _ => false

mutual

/-- Every fused site satisfies `site` (alternatives). -/
def siteAlt (site : List VarId → VarId → Nat → Code → Bool) (objVars : List VarId) :
    Alt Code → Bool
  | .ctorAlt _ ob sb body =>
    let ov1 := ob.foldl (fun acc v => setVarType acc v .obj) objVars
    let ov2 := sb.foldl (fun acc (v, s) => setVarType acc v (.scalar s)) ov1
    siteCode site ov2 body
  | .litAlt _ body => siteCode site objVars body

def siteAltList (site : List VarId → VarId → Nat → Code → Bool) (objVars : List VarId) :
    List (Alt Code) → Bool
  | [] => true
  | a :: rest => siteAlt site objVars a && siteAltList site objVars rest

def siteOpt (site : List VarId → VarId → Nat → Code → Bool) (objVars : List VarId) :
    Option Code → Bool
  | none => true
  | some d => siteCode site objVars d

/-- Every `rcDec` site satisfies `site objVars slot n (perceusCode objVars k)`, with the
    pass's own `objVars` threading. -/
def siteCode (site : List VarId → VarId → Nat → Code → Bool) (objVars : List VarId) :
    Code → Bool
  | .letLit dst ty _ k => siteCode site (setVarType objVars dst ty) k
  | .letOp dst ty _ _ k => siteCode site (setVarType objVars dst ty) k
  | .alloc dst _ _ _ k => siteCode site (setVarType objVars dst .obj) k
  | .reuse dst _ _ _ _ k => siteCode site (setVarType objVars dst .obj) k
  | .rcInc _ _ k => siteCode site objVars k
  | .rcDec slot n k => siteCode site objVars k && site objVars slot n (perceusCode objVars k)
  | .call dst ty _ _ k => siteCode site (setVarType objVars dst ty) k
  | .cases _ alts default? => siteAltList site objVars alts && siteOpt site objVars default?
  | .jp _ params body k =>
    siteCode site (params.foldl (fun acc p => setVarType acc p.id p.ty) objVars) body &&
      siteCode site objVars k
  | .jmp _ _ => true
  | .guard _ fast ref => siteCode site objVars fast && siteCode site objVars ref
  | .ret _ => true
  | .unreachable => true

end

/-- Site check of `SlotUnread`: a fused site's code after the `rcDec` never mentions `slot`. -/
def unreadSite (objVars : List VarId) (slot : VarId) (n : Nat) (k' : Code) : Bool :=
  n == 0 || !fuses objVars slot n k' || !k'.usesVar slot

/-- Site check of `FusionFree`: the site does not fuse. -/
def noFuseSite (objVars : List VarId) (slot : VarId) (n : Nat) (k' : Code) : Bool :=
  n == 0 || !fuses objVars slot n k'

/-- The `objVars` the pass starts a declaration with. -/
def initObjs (d : Decl) : List VarId := (d.params.filter (·.ty == .obj)).map (·.id)

/-- **The requested fragment**: after every fused `rcDec`, the code never mentions `slot`. -/
def SlotUnread (m : Module) : Prop := ∀ d ∈ m.decls, siteCode unreadSite (initObjs d) d.body = true

/-- **The sound fragment**: no `rcDec`+`alloc` site fuses. -/
def FusionFree (m : Module) : Prop := ∀ d ∈ m.decls, siteCode noFuseSite (initObjs d) d.body = true

instance : DecidablePred SlotUnread := fun m =>
  inferInstanceAs (Decidable (∀ d ∈ m.decls, _ = true))

instance : DecidablePred FusionFree := fun m =>
  inferInstanceAs (Decidable (∀ d ∈ m.decls, _ = true))

/-- `FusionFree` is the stronger predicate. -/
theorem noFuse_unread : ∀ ov slot n k', noFuseSite ov slot n k' = true → unreadSite ov slot n k' = true := by
  intro ov slot n k' h
  simp only [noFuseSite, unreadSite, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)

theorem runDecl_body (d : Decl) : (runDecl d).body = perceusCode (initObjs d) d.body := rfl

/-- On a non-fusing site, the pass keeps the `rcDec` (or drops it when `n = 0`). -/
theorem perceusCode_rcDec_noFuse {ov : List VarId} {slot : VarId} {n : Nat} {k : Code}
    (h : noFuseSite ov slot n (perceusCode ov k) = true) :
    perceusCode ov (.rcDec slot n k) =
      if n == 0 then perceusCode ov k else .rcDec slot n (perceusCode ov k) := by
  simp only [noFuseSite, Bool.or_eq_true, Bool.not_eq_true'] at h
  by_cases hn : n = 0
  · subst hn; simp [perceusCode]
  · have hn' : (n == 0) = false := by simpa using hn
    rcases h with h | h
    · simp [hn'] at h
    · simp only [perceusCode, hn', Bool.false_eq_true, ↓reduceIte]
      generalize perceusCode ov k = k' at h ⊢
      cases k' with
      | alloc dst tag objs scalars kRest =>
        simp only [fuses] at h
        simp only [h, Bool.false_eq_true, ↓reduceIte]
      | _ => rfl

end LeanNative.Proofs.Passes.PerceusFrag
