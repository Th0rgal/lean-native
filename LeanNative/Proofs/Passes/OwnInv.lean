import LeanNative.Proofs.Passes.OwnArgs

/-!
# The invariants of `perceus_osim` (`LeanNative.Proofs.Passes.OwnInv`)

* `FInv S R env h`: the reference-side frame invariant (`OwnFrame`).
* `deadOf S`: the variables of unusable classes; the environments are related outside them.
* `InRange ρ env`, `JsInR ρ jps`: every optimized pointer, live or dead, is in the range of the
  renaming, so the optimized state is self-related by the identity below `nextAddr` (borrow
  cancellation runs on the real optimized state).
* `OJPRel`: a join-point closure, its optimized copy and its static entry. The captured state is
  related on the variables usable *now*, so a fusion that frees an unusable cell keeps it.
* `decOK`: after every `rcDec _ 1`, the continuation is not rewritten into an `alloc` by
  zero-count elision or borrow cancellation (see `OwnCases5`); join-point bodies carry it.
* `LiftO ρ₀ ρr Q`: the lifted postcondition extends the base map `ρ₀` (the caller's map on what
  the caller can still reach) and keeps the range of `ρr`.
* `OPost rt R h₀`: the callee returns an RC-faithful, shaped heap that preserves the caller's
  reachable cells, and a result of the declared kind.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename

/-- The frame invariant. -/
def FInv (S : OSt) (R : List Val) (env : VarEnv) (h : Heap) : Prop :=
  SWF S ∧ (keys S.1).Nodup ∧ CV S env ∧ (∀ x, lk S.1 x = none → env.lookup? x = none) ∧
    RcInv h (R ++ FT S.2.1 env) ∧ HeapShaped h ∧ KindL R h env S.2.1

/-- Variables of unusable classes. -/
def deadOf (S : OSt) : List VarId := (S.1.filter (fun e => !varU S e.1)).map (·.1)

theorem not_dead_of_usable {S : OSt} {x : VarId} (h : varU S x = true) : x ∉ deadOf S := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have := (List.mem_filter.mp he).2
  rw [h] at this; cases this

theorem lk_ne_none_of_mem {α : Type} {l : List (VarId × α)} {e : VarId × α} (h : e ∈ l) :
    lk l e.1 ≠ none := by
  unfold lk; intro hn
  rw [Option.map_eq_none_iff, List.find?_eq_none] at hn
  exact absurd (hn e h) (by simp)

theorem not_dead_of_unbound {S : OSt} {x : VarId} (h : lk S.1 x = none) : x ∉ deadOf S := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact lk_ne_none_of_mem (List.mem_filter.mp he).1 h

theorem varU_of_not_dead {S : OSt} {x : VarId} (h : x ∉ deadOf S) (hb : lk S.1 x ≠ none) : varU S x = true := by
  cases hu : varU S x
  · exfalso; apply h
    cases hl : lk S.1 x with
    | none => exact absurd hl hb
    | some c =>
      have hm := mem_of_lk hl
      exact List.mem_map.mpr ⟨(x, c), List.mem_filter.mpr ⟨hm, by simp [hu]⟩, rfl⟩
  · rfl

/-- The range of `ρ` is kept by `ρ'`. -/
def RangeSub (ρ ρ' : AMap) : Prop := ∀ a b, ρ a = some b → ∃ a', ρ' a' = some b

/-- Every optimized pointer of the environment is in the range of `ρ`. -/
def InRange (ρ : AMap) (env : VarEnv) : Prop := ∀ x b, env.lookup? x = some (.ptr b) → ∃ a, ρ a = some b

mutual
def JInR (ρ : AMap) : JPEntry → Prop
  | .mk _ _ cap cj _ => InRange ρ cap ∧ JsInR ρ cj

def JsInR (ρ : AMap) : List JPEntry → Prop
  | [] => True
  | e :: r => JInR ρ e ∧ JsInR ρ r
end

/-- `Sd`'s variables and classes are a suffix (up to tokens) of `S`'s. -/
def Older (Sd S : OSt) : Prop :=
  (∃ P, S.1 = P ++ Sd.1) ∧ ∃ P I, S.2.1 = P ++ I ∧ Shp Sd.2.1 I

/-- A static join-point entry. -/
abbrev JEnt := JoinPointId × List (VarId × Nat) × List Param × List VarId

/-- The continuation of a fusable `rcDec` is not rewritten into an `alloc` by the pass. -/
def decHead : Code → Bool
  | .rcInc _ 0 _ | .rcDec _ 0 _ => false
  | .rcInc _ _ (.rcInc _ _ _) | .rcInc _ _ (.rcDec _ _ _) => false
  | _ => true

mutual
/-- `decHead` after every `rcDec _ 1`. -/
def decOK : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k
  | .call _ _ _ _ k => decOK k
  | .rcDec _ n k => (n != 1 || decHead k) && decOK k
  | .cases _ alts d => decOKAlts alts && decOKOpt d
  | .jp _ _ b k => decOK b && decOK k
  | .guard _ f r => decOK f && decOK r
  | .jmp _ _ | .ret _ | .unreachable => true

def decOKAlts : List (Alt Code) → Bool
  | [] => true
  | .ctorAlt _ _ _ b :: rest => decOK b && decOKAlts rest
  | .litAlt _ b :: rest => decOK b && decOKAlts rest

def decOKOpt : Option Code → Bool
  | none => true
  | some d => decOK d
end

mutual
/-- A join-point closure, its optimized copy and its static entry, relative to the current static
    state `S` and reference environment `env`. The closure's static state `Sd` is older than `B`
    (the current state at top level, the enclosing closure's state when nested). -/
def OJPRel (sig : Sig) (rt : Bool) (ρ : AMap) (S : OSt) (env : VarEnv) (B : OSt) (je : JEnt) :
    JPEntry → JPEntry → Prop
  | .mk i ps capR cjR bR, .mk i' ps' capO cjO bO =>
    i = je.1 ∧ i' = je.1 ∧ ps = je.2.2.1 ∧ ps' = je.2.2.1 ∧
    ∃ (Sd : OSt) (ov : List VarId),
      je.2.1 = needOf Sd je.2.2.2 ∧ je.2.2.2 = relevant Sd bR ∧
      (∃ Sb, bindParams (Sd.1, restrict Sd je.2.2.2, je :: Sd.2.2.filter (·.1 != je.1)) ps = some Sb ∧
        okCode sig rt Sb bR = true) ∧
      decOK bR = true ∧ bO = perceusCode ov bR ∧ SWF Sd ∧ Older Sd B ∧
      (∀ x c, lk Sd.1 x = some c → capR.lookup? x = env.lookup? x) ∧
      (∀ x, lk Sd.1 x = none → capR.lookup? x = none ∧ capO.lookup? x = none) ∧
      (∀ x c, lk Sd.1 x = some c → varU S x = true → OptValRel ρ (capR.lookup? x) (capO.lookup? x)) ∧
      OJpsRel sig rt ρ S env Sd Sd.2.2 cjR cjO

def OJpsRel (sig : Sig) (rt : Bool) (ρ : AMap) (S : OSt) (env : VarEnv) (B : OSt) :
    List JEnt → List JPEntry → List JPEntry → Prop
  | je :: J, eR :: r, eO :: s => OJPRel sig rt ρ S env B je eR eO ∧ OJpsRel sig rt ρ S env B J r s
  | [], [], [] => True
  | _, _, _ => False
end

/-- The lifted postcondition: extends `ρ₀`, keeps the range of `ρr`. -/
def LiftO (ρ₀ ρr : AMap) (Q : Val → Heap → Prop) : Val → Heap → Prop :=
  fun w hO => ∃ ρ', AExt ρ₀ ρ' ∧ RangeSub ρr ρ' ∧ ∃ v hR, Q v hR ∧ ValRel ρ' v w ∧ HeapRel 0 ρ' hR hO

/-- What a callee guarantees its caller. -/
def OPost (rt : Bool) (R : List Val) (h₀ : Heap) (v : Val) (h : Heap) : Prop :=
  RcInv h (R ++ [v]) ∧ Pres R h₀ h ∧ HeapShaped h ∧ (rt = true → ∀ a, v ≠ .ptr a) ∧ (rt = false → ObjShaped v)

/-- **The simulation motive** for one reference evaluation. -/
def OMotive (progO : ProgEnv) (sig : Sig) (rt : Bool) (envR : VarEnv) (jpsR : JPEnv) (hR : Heap)
    (c : Code) (Q : Val → Heap → Prop) : Prop :=
  ∀ {S : OSt} {R : List Val} {h₀ : Heap} {ρ₀ ρr ρ : AMap} {hO : Heap} {envO : VarEnv} {jpsO : JPEnv}
    {ov : List VarId},
    FInv S R envR hR → Pres R h₀ hR → AExt ρ₀ ρ → RangeSub ρr ρ → (∀ a b, ρ₀ a = some b → Reach R hR a) →
    HeapRel 0 ρ hR hO → EnvRel ρ (deadOf S) envR envO → InRange ρ envO → JsInR ρ jpsO →
    OJpsRel sig rt ρ S envR S S.2.2 jpsR jpsO → okCode sig rt S c = true →
    OmniEval progO envO jpsO hO (perceusCode ov c) (LiftO ρ₀ ρr (fun v h => Q v h ∧ OPost rt R h₀ v h))

/-- **The fused motive** for an `alloc` that follows a reference `rcDec slot 1` (spent in `S0`). -/
def OFused (progO : ProgEnv) (sig : Sig) (rt : Bool) (envR : VarEnv) (jpsR : JPEnv) (hR : Heap)
    (dst : VarId) (tag : Nat) (objs : List VarId) (scs : List (VarId × ScalarTy)) (k0 : Code)
    (Q : Val → Heap → Prop) : Prop :=
  ∀ {S0 S : OSt} {R : List Val} {h₀ hR0 : Heap} {ρ₀ ρr ρ : AMap} {hO : Heap} {envO : VarEnv}
    {jpsO : JPEnv} {ov : List VarId} {slot : VarId} {vs : Val},
    FInv S0 R envR hR0 → Pres R h₀ hR0 → AExt ρ₀ ρ → RangeSub ρr ρ →
    (∀ a b, ρ₀ a = some b → Reach R hR0 a) →
    HeapRel 0 ρ hR0 hO → EnvRel ρ (deadOf S0) envR envO → InRange ρ envO → JsInR ρ jpsO →
    OJpsRel sig rt ρ S0 envR S0 S0.2.2 jpsR jpsO →
    varU S0 slot = true → take S0 slot 1 = some S → envR.lookup? slot = some vs →
    heapRcDec hR0 vs 1 = some hR → slot ∉ objs → okCode sig rt S (.alloc dst tag objs scs k0) = true →
    OmniEval progO envO jpsO hO (.reuse dst slot tag objs scs (perceusCode (setVarType ov dst .obj) k0))
      (LiftO ρ₀ ρr (fun v h => Q v h ∧ OPost rt R h₀ v h))

end LeanNative.Proofs.Passes.Own
