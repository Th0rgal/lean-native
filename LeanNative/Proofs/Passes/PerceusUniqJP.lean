import LeanNative.Proofs.Passes.PerceusCancel
import LeanNative.Proofs.Passes.PerceusSimJP
import LeanNative.Proofs.Passes.PerceusUniq
import LeanNative.Proofs.Passes.PerceusUniqHeap

/-!
# Join points, environments and occurrences for the unique-slot simulation
(`LeanNative.Proofs.Passes.PerceusUniqJP`)

* `perceusCode_usesVar`: the pass introduces no new variable occurrences (so variables made dead by
  a fusion stay unused in the optimized code).
* `UJPRel` / `UJpsRel`: a join point and its transformed copy, with a captured environment related
  outside a dead set, and a body in the `LocalUnique` fragment. `ujpsRel_self` gives the identity
  self-relation that `omniEval_rename` needs.
* `cleanEnv D env` rebinds the dead variables `D` to `unit`, so the optimized environment becomes
  self-related by the identity (`envRel_clean_self`), and `envRel_clean_to` transports back.
* `evalPrimOp_avoid`: primitive operations return `.ptr a` only by copying it, when no cell stores
  it. `cellAvoid_alloc*`: allocation keeps cells avoiding a tracked address.
-/

namespace LeanNative.Proofs.Passes.PerceusUniq

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-! ## Occurrences -/

theorem cancel_usesVar {y : VarId} (x : VarId) :
    ∀ (n : Nat) (k : Code) {kb : Code}, cancelReadOnlyBorrow? x n k = some kb →
      k.usesVar y = false → kb.usesVar y = false
  | n, .rcDec src m kRest, kb, hc, hu => by
    simp only [cancelReadOnlyBorrow?] at hc
    simp only [Code.usesVar, Bool.or_eq_false_iff] at hu
    split at hc
    · rename_i hs
      split at hc
      · cases hc; exact hu.2
      · split at hc
        · cases hc
          simp only [beq_iff_eq] at hs; subst hs
          simp only [Code.usesVar, hu.1, hu.2, Bool.or_self]
        · cases hc
    · cases hc
  | n, .letLit dst ty lit k, kb, hc, hu => by
    simp only [cancelReadOnlyBorrow?] at hc
    split at hc
    · cases hc
    · cases hk : cancelReadOnlyBorrow? x n k with
      | none => rw [hk] at hc; cases hc
      | some kb' =>
        rw [hk] at hc; cases hc
        simp only [Code.usesVar] at hu ⊢
        split
        · rfl
        · rename_i hd; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hu
          exact cancel_usesVar x n k hk hu
  | n, .letOp dst ty op args k, kb, hc, hu => by
    simp only [cancelReadOnlyBorrow?] at hc
    split at hc
    · cases hc
    · cases hk : cancelReadOnlyBorrow? x n k with
      | none => rw [hk] at hc; cases hc
      | some kb' =>
        rw [hk] at hc; cases hc
        simp only [Code.usesVar, Bool.or_eq_false_iff] at hu ⊢
        refine ⟨hu.1, ?_⟩
        split
        · rfl
        · rename_i hd; have h2 := hu.2; simp only [hd, Bool.false_eq_true, ↓reduceIte] at h2
          exact cancel_usesVar x n k hk h2
  | _, .alloc .., _, hc, _ => by simp [cancelReadOnlyBorrow?] at hc
  | _, .reuse .., _, hc, _ => by simp [cancelReadOnlyBorrow?] at hc
  | _, .rcInc .., _, hc, _ => by simp [cancelReadOnlyBorrow?] at hc
  | _, .call .., _, hc, _ => by simp [cancelReadOnlyBorrow?] at hc
  | _, .cases .., _, hc, _ => by simp [cancelReadOnlyBorrow?] at hc
  | _, .jp .., _, hc, _ => by simp [cancelReadOnlyBorrow?] at hc
  | _, .jmp .., _, hc, _ => by simp [cancelReadOnlyBorrow?] at hc
  | _, .guard .., _, hc, _ => by simp [cancelReadOnlyBorrow?] at hc
  | _, .ret _, _, hc, _ => by simp [cancelReadOnlyBorrow?] at hc
  | _, .unreachable, _, hc, _ => by simp [cancelReadOnlyBorrow?] at hc

theorem cancelOr_usesVar {y src : VarId} (hs : src ≠ y) (n : Nat) {k : Code}
    (hu : k.usesVar y = false) : (cancelOr src n k).usesVar y = false := by
  unfold cancelOr
  cases hc : cancelReadOnlyBorrow? src n k with
  | some kb => exact cancel_usesVar src n k hc hu
  | none =>
    have : (src == y) = false := by simpa using hs
    simp [Code.usesVar, this, hu]

theorem incOut_usesVar {y src : VarId} (hs : src ≠ y) (n : Nat) {k : Code}
    (hu : k.usesVar y = false) : (incOut src n k).usesVar y = false := by
  unfold incOut
  split
  · rename_i src2 m k2
    split
    · simp only [Code.usesVar, Bool.or_eq_false_iff] at hu
      exact cancelOr_usesVar hs _ hu.2
    · exact cancelOr_usesVar hs _ hu
  · exact cancelOr_usesVar hs _ hu

mutual
theorem perceusAlt_usesVar (y : VarId) : ∀ (ov : List VarId) (a : Alt Code),
    Code.usesVarAlt y a = false → Code.usesVarAlt y (perceusAlt ov a) = false
  | ov, .ctorAlt t ob sb body, h => by
    simp only [Code.usesVarAlt, perceusAlt] at h ⊢
    split
    · rfl
    · rename_i hb; simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      exact perceusCode_usesVar y _ body h
  | ov, .litAlt l body, h => by
    simp only [Code.usesVarAlt, perceusAlt] at h ⊢
    exact perceusCode_usesVar y ov body h

theorem perceusAltList_usesVar (y : VarId) : ∀ (ov : List VarId) (as : List (Alt Code)),
    Code.usesVarAltList y as = false → Code.usesVarAltList y (perceusAltList ov as) = false
  | _, [], _ => rfl
  | ov, a :: r, h => by
    simp only [Code.usesVarAltList, perceusAltList, Bool.or_eq_false_iff] at h ⊢
    exact ⟨perceusAlt_usesVar y ov a h.1, perceusAltList_usesVar y ov r h.2⟩

/-- The pass introduces no new variable occurrences. -/
theorem perceusCode_usesVar (y : VarId) : ∀ (ov : List VarId) (c : Code),
    c.usesVar y = false → (perceusCode ov c).usesVar y = false
  | ov, .letLit dst ty lit k, h => by
    simp only [Code.usesVar, perceusCode] at h ⊢
    split
    · rfl
    · rename_i hd; simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      exact perceusCode_usesVar y _ k h
  | ov, .letOp dst ty op args k, h => by
    simp only [Code.usesVar, perceusCode, Bool.or_eq_false_iff] at h ⊢
    refine ⟨h.1, ?_⟩
    split
    · rfl
    · rename_i hd; have h2 := h.2; simp only [hd, Bool.false_eq_true, ↓reduceIte] at h2
      exact perceusCode_usesVar y _ k h2
  | ov, .alloc dst tag objs scs k, h => by
    simp only [Code.usesVar, perceusCode, Bool.or_eq_false_iff] at h ⊢
    refine ⟨h.1, ?_⟩
    split
    · rfl
    · rename_i hd; have h2 := h.2; simp only [hd, Bool.false_eq_true, ↓reduceIte] at h2
      exact perceusCode_usesVar y _ k h2
  | ov, .reuse dst slot tag objs scs k, h => by
    simp only [Code.usesVar, perceusCode, Bool.or_eq_false_iff] at h ⊢
    refine ⟨h.1, ?_⟩
    split
    · rfl
    · rename_i hd; have h2 := h.2; simp only [hd, Bool.false_eq_true, ↓reduceIte] at h2
      exact perceusCode_usesVar y _ k h2
  | ov, .rcInc src n k, h => by
    rw [perceusCode_rcInc]
    simp only [Code.usesVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    have hk := perceusCode_usesVar y ov k h.2
    split
    · exact hk
    · exact incOut_usesVar h.1 n hk
  | ov, .rcDec slot n k, h => by
    simp only [Code.usesVar, Bool.or_eq_false_iff] at h
    have hk := perceusCode_usesVar y ov k h.2
    rw [perceusCode]
    split
    · exact hk
    · generalize perceusCode ov k = k' at hk ⊢
      cases k' with
      | alloc dst tag objs scs kRest =>
        simp only
        split
        · simp only [Code.usesVar, Bool.or_eq_false_iff] at hk ⊢
          exact ⟨⟨⟨h.1, hk.1.1⟩, hk.1.2⟩, hk.2⟩
        · simp only [Code.usesVar, Bool.or_eq_false_iff] at hk ⊢
          exact ⟨h.1, hk⟩
      | _ => exact Bool.or_eq_false_iff.mpr ⟨h.1, hk⟩
  | ov, .call dst ty fn args k, h => by
    simp only [Code.usesVar, perceusCode, Bool.or_eq_false_iff] at h ⊢
    refine ⟨h.1, ?_⟩
    split
    · rfl
    · rename_i hd; have h2 := h.2; simp only [hd, Bool.false_eq_true, ↓reduceIte] at h2
      exact perceusCode_usesVar y _ k h2
  | ov, .cases scrut alts d, h => by
    simp only [perceusCode]
    unfold Code.usesVar at h ⊢
    simp only [Bool.or_eq_false_iff] at h ⊢
    refine ⟨⟨h.1.1, perceusAltList_usesVar y ov alts h.1.2⟩, ?_⟩
    cases d with
    | none => rfl
    | some c => simp only [perceusOpt] at h ⊢; exact perceusCode_usesVar y ov c h.2
  | ov, .jp id ps body k, h => by
    simp only [Code.usesVar, perceusCode, Bool.or_eq_false_iff] at h ⊢
    refine ⟨?_, perceusCode_usesVar y ov k h.2⟩
    split
    · rfl
    · rename_i hb; have h1 := h.1; simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1
      exact perceusCode_usesVar y _ body h1
  | ov, .jmp id args, h => by simpa [perceusCode] using h
  | ov, .guard g f r, h => by
    simp only [Code.usesVar, perceusCode, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨h.1.1, perceusCode_usesVar y ov f h.1.2⟩, perceusCode_usesVar y ov r h.2⟩
  | ov, .ret x, h => by simpa [perceusCode] using h
  | ov, .unreachable, h => h
end


/-! ## Join points -/

mutual
/-- A join point and its Perceus-transformed copy in the unique-slot fragment. -/
def UJPRel (ρ : AMap) : JPEntry → JPEntry → Prop
  | .mk i ps capR cjR bR, .mk i' ps' capO cjO bO =>
    i = i' ∧ ps = ps' ∧ UJpsRel ρ cjR cjO ∧
      (∃ D, EnvRel ρ D capR capO ∧
        ∀ x ∈ D, (!(ps.map (·.id)).contains x) = true → bR.usesVar x = false) ∧
      ∃ ov, bO = perceusCode ov bR ∧ luCode ov [] bR = true

def UJpsRel (ρ : AMap) : List JPEntry → List JPEntry → Prop
  | [], [] => True
  | a :: r, b :: s => UJPRel ρ a b ∧ UJpsRel ρ r s
  | _, _ => False
end

mutual
theorem ujpRel_mono {ρ ρ' : AMap} (he : AExt ρ ρ') : ∀ {a b : JPEntry}, UJPRel ρ a b → UJPRel ρ' a b
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [UJPRel] at h ⊢
    obtain ⟨h1, h2, hJ, ⟨D, hE, hU⟩, hb⟩ := h
    exact ⟨h1, h2, ujpsRel_mono he hJ, ⟨D, envRel_mono he (fun _ hm => hm) hE, hU⟩, hb⟩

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
theorem ujpRel_self {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {e1 e2 : JPEntry}, UJPRel ρ e1 e2 → RJPRel (idBelow N) e2 e2
  | .mk _ _ _ _ _, .mk _ _ _ _ _, h => by
    simp only [UJPRel] at h
    simp only [RJPRel]
    obtain ⟨rfl, rfl, hJ, ⟨D, hE, hU⟩, ov, rfl, -⟩ := h
    exact ⟨trivial, trivial, trivial, ujpsRel_self hb hJ, D, envRel_bound_self hb hE,
      fun x hx hn => perceusCode_usesVar x ov _ (hU x hx hn)⟩

theorem ujpsRel_self {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {l1 l2 : List JPEntry}, UJpsRel ρ l1 l2 → RJpsRel (idBelow N) l2 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨ujpRel_self hb h.1, ujpsRel_self hb h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

/-! ## Environments -/

/-- Rebind the dead variables to `unit`. -/
def cleanEnv (D : List VarId) (env : VarEnv) : VarEnv := D.foldl (fun e x => e.bind x .unit) env

theorem lookup_cleanEnv : ∀ (D : List VarId) (env : VarEnv) (y : VarId),
    (cleanEnv D env).lookup? y = if y ∈ D then some .unit else env.lookup? y
  | [], env, y => by simp [cleanEnv]
  | x :: D, env, y => by
    simp only [cleanEnv, List.foldl_cons] at *
    rw [show List.foldl (fun e x => e.bind x .unit) (env.bind x .unit) D = cleanEnv D (env.bind x .unit)
      from rfl, lookup_cleanEnv D, lookup_bind]
    by_cases h1 : y ∈ D
    · simp [h1]
    · by_cases h2 : y = x
      · simp [h2]
      · simp [h1, h2]

theorem envRel_clean {ρ : AMap} {D : List VarId} {envR envO : VarEnv} (hE : EnvRel ρ D envR envO) :
    EnvRel ρ D envR (cleanEnv D envO) := by
  intro y hy
  rw [lookup_cleanEnv]; simp only [hy, ↓reduceIte]
  exact hE y hy

theorem envRel_clean_self {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) {D : List VarId}
    {envR envO : VarEnv} (hE : EnvRel ρ D envR envO) :
    EnvRel (idBelow N) [] (cleanEnv D envO) (cleanEnv D envO) := by
  intro y _
  rw [lookup_cleanEnv]
  split
  · exact (rfl : Val.unit = Val.unit)
  · rename_i hy
    exact envRel_bound_self hb hE y hy

theorem envRel_clean_to {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) {D : List VarId}
    {envR envO : VarEnv} (hE : EnvRel ρ D envR envO) :
    EnvRel (idBelow N) D (cleanEnv D envO) envO := by
  intro y hy
  rw [lookup_cleanEnv]; simp only [hy, ↓reduceIte]
  exact envRel_bound_self hb hE y hy

/-- Bind `x` on both sides, where `x` is excluded from the relation. -/
theorem envRel_bind_skip {ρ : AMap} {D D' : List VarId} {envR envO : VarEnv} (hE : EnvRel ρ D envR envO)
    (x : VarId) (v w : Val) (hx : x ∈ D') (hD : ∀ y, y ∉ D' → y ∉ D) :
    EnvRel ρ D' (envR.bind x v) (envO.bind x w) := by
  intro y hy
  have hyx : y ≠ x := fun e => hy (e ▸ hx)
  rw [lookup_bind, lookup_bind]
  simp only [hyx, ↓reduceIte]
  exact hE y (hD y hy)

/-! ## Primitive operations and allocation avoid a tracked address -/

/-- Only `copy` can return an argument pointer, and `projObj` returns a field; so with no cell
    storing `.ptr a`, a primitive operation returns `.ptr a` only by copying it. -/
theorem evalPrimOp_avoid {op : PrimOp} {args : List Val} {h : Heap} {a : Addr} {v : Val}
    (hA : CellAvoid h a) (hcopy : op = .copy → ∀ u ∈ args, u ≠ .ptr a)
    (he : evalPrimOp op args h = some v) : v ≠ .ptr a := by
  unfold evalPrimOp at he
  split at he
  · split at he
    · cases he; exact hcopy rfl _ List.mem_cons_self
    · cases he
  all_goals (try simp only at he)
  all_goals (repeat' split at he)
  all_goals
    first
    | (cases he; done)
    | (cases he; simp; done)
    | skip
  all_goals (try simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he)
  case h_29 =>
    obtain ⟨o, hl, hv⟩ := he
    intro e; subst e
    exact hA _ o hl (List.mem_of_getElem? hv)
  case h_30 =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨o, -, he⟩ := he
    split at he
    · cases he
    · intro e; subst e; revert he; cases lookupScalarAtByte? _ _ _ <;> simp
  case h_31 => obtain ⟨o, -, rfl⟩ := he; simp
  case h_33 => obtain ⟨o, -, rfl⟩ := he; simp

theorem cellAvoid_alloc_fresh {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) {tag : Nat}
    {objs objs' : List Val} {scs : List (ScalarTy × BitVec 64)} (hobjs : ValsRel ρ objs objs') :
    CellAvoid { hR.writeCell hR.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs } with
      nextAddr := hR.nextAddr + 1 } hR.nextAddr := by
  intro c o hl hm
  show False
  have hl' : (hR.writeCell hR.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs }).lookup? c
      = some o := hl
  by_cases e : hR.nextAddr = c
  · subst e
    rw [lookup_writeCell_self _ _ _ (Nat.le_refl 1)] at hl'
    cases hl'
    obtain ⟨b, hb⟩ := valsRel_dom hobjs _ hm
    exact Nat.lt_irrefl _ (H.bound _ _ hb).1
  · rw [lookup_writeCell_ne _ _ e] at hl'
    exact cellAvoid_fresh H c o hl' hm

theorem cellAvoid_alloc_other {hR : Heap} {a : Addr} (hA : CellAvoid hR a) {tag : Nat} {objs : List Val}
    {scs : List (ScalarTy × BitVec 64)} (hobjs : Val.ptr a ∉ objs) (N : Addr) :
    CellAvoid { hR.writeCell N { rc := 1, tag := tag, objs := objs, scalars := scs } with
      nextAddr := N + 1 } a := by
  intro c o hl
  have hl' : (hR.writeCell N { rc := 1, tag := tag, objs := objs, scalars := scs }).lookup? c
      = some o := hl
  by_cases e : N = c
  · subst e; rw [lookup_writeCell_self _ _ _ (Nat.le_refl 1)] at hl'; cases hl'; exact hobjs
  · rw [lookup_writeCell_ne _ _ e] at hl'; exact hA c o hl'

theorem ptr_not_mem_of_valsRel_eraseA {ρ : AMap} {a : Addr} :
    ∀ {vs ws : List Val}, ValsRel (eraseA ρ a) vs ws → Val.ptr a ∉ vs := by
  intro vs ws h hm
  obtain ⟨b, hb⟩ := valsRel_dom h _ hm
  simp [eraseA] at hb

theorem eraseA_fuseMap {ρ : AMap} {a N b : Addr} (hN : ρ N = none) :
    eraseA (fuseMap ρ a N b) N = eraseA ρ a := by
  funext c
  simp only [eraseA, fuseMap]
  by_cases e1 : c = N
  · subst e1
    by_cases e2 : c = a
    · simp [e2]
    · simp [e2, hN]
  · simp [e1]

/-! ## Alternatives -/

theorem luAltList_mem {ov : List VarId} :
    ∀ {alts : List (Alt Code)} {a : Alt Code}, luAltList ov alts = true → a ∈ alts →
      luCode (altOv ov a) [] (altBody a) = true
  | [], _, _, hm => by simp at hm
  | b :: r, a, h, hm => by
    simp only [luAltList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · cases a with
      | ctorAlt _ _ _ _ => exact h.1
      | litAlt _ _ => exact h.1
    · exact luAltList_mem h.2 hm

end LeanNative.Proofs.Passes.PerceusUniq
