import LeanNative.Proofs.Passes.OwnPass

/-!
# Per-declaration simulation (`LeanNative.Proofs.Passes.OwnClosure1`)

`callsIn P c`: every call in `c` targets a name satisfying `P`. `perceus_osimP` is `perceus_osim`
with the checker obligations required only of the declarations named by `P`, for codes whose calls
(and whose join-point closures' calls) stay inside `P`.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Transform.PerceusReuse (runDecl)

mutual
/-- Every call in the code targets a name satisfying `P`. -/
def callsIn (P : String → Bool) : Code → Bool
  | .letLit _ _ _ k | .letOp _ _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k
  | .rcDec _ _ k => callsIn P k
  | .call _ _ fn _ k => P fn && callsIn P k
  | .cases _ alts d => callsInAlts P alts && callsInOpt P d
  | .jp _ _ b k => callsIn P b && callsIn P k
  | .guard _ f r => callsIn P f && callsIn P r
  | .jmp _ _ | .ret _ | .unreachable => true

def callsInAlts (P : String → Bool) : List (Alt Code) → Bool
  | [] => true
  | .ctorAlt _ _ _ b :: rest => callsIn P b && callsInAlts P rest
  | .litAlt _ b :: rest => callsIn P b && callsInAlts P rest

def callsInOpt (P : String → Bool) : Option Code → Bool
  | none => true
  | some d => callsIn P d
end

mutual
/-- `callsIn` for a join-point closure and the closures it captured. -/
def JCalls (P : String → Bool) : JPEntry → Prop
  | .mk _ _ _ cj b => callsIn P b = true ∧ JsCalls P cj

def JsCalls (P : String → Bool) : List JPEntry → Prop
  | [] => True
  | e :: r => JCalls P e ∧ JsCalls P r
end

theorem jsCalls_filter {P : String → Bool} (id : JoinPointId) :
    ∀ {l : List JPEntry}, JsCalls P l → JsCalls P (l.filter (fun e => e.id != id))
  | [], _ => by simp [JsCalls]
  | e :: r, h => by
    simp only [JsCalls] at h
    simp only [List.filter_cons]
    split
    · exact ⟨h.1, jsCalls_filter id h.2⟩
    · exact jsCalls_filter id h.2

theorem jsCalls_find {P : String → Bool} {p : JPEntry → Bool} :
    ∀ {l : List JPEntry} {e : JPEntry}, JsCalls P l → l.find? p = some e → JCalls P e
  | [], _, _, hf => by simp at hf
  | e' :: r, e, h, hf => by
    simp only [JsCalls] at h
    simp only [List.find?_cons] at hf
    split at hf
    · cases hf; exact h.1
    · exact jsCalls_find h.2 hf

theorem callsInAlts_mem {P : String → Bool} : ∀ {alts : List (Alt Code)}, callsInAlts P alts = true →
    ∀ a ∈ alts, callsIn P (altBody a) = true
  | [], _, _, ha => absurd ha List.not_mem_nil
  | b :: r, h, a, ha => by
    cases b <;> simp only [callsInAlts, Bool.and_eq_true] at h <;>
      rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact callsInAlts_mem h.2 a ha
    · exact h.1
    · exact callsInAlts_mem h.2 a ha

theorem callsIn_branch {P : String → Bool} {sv : Val} {h : Heap} {env env' : VarEnv}
    {alts : List (Alt Code)} {d : Option Code} {br : Code} (hA : callsInAlts P alts = true)
    (hD : callsInOpt P d = true) (hM : matchCases sv h env alts d = some (env', br)) :
    callsIn P br = true := by
  rcases matchCases_ref hM with ⟨rfl, -⟩ | ⟨a, ha, rfl, -⟩
  · simpa [callsInOpt] using hD
  · exact callsInAlts_mem hA a ha

/-- **The per-declaration simulation.** -/
theorem perceus_osimP {progR progO : ProgEnv} (hDecls : progO.decls = progR.decls.map runDecl)
    (hExtEq : progO.extCall = progR.extCall) (hX : ExtRename 0 progO) {sig : Sig}
    (hsig : ∀ fn n d, progR.decls.find? (·.name == fn) = some d → sig fn n = (d.params, d.retTy != .obj))
    {P : String → Bool}
    (hOK : ∀ fn d, progR.decls.find? (·.name == fn) = some d → P fn = true →
      okDecl sig d = true ∧ decOK d.body = true ∧ callsIn P d.body = true)
    (hExt : ExtOwn sig progR) {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hev : OmniEval progR env jps h c Q) :
    ∀ rt, decOK c = true → callsIn P c = true → JsCalls P jps → OMotive progO sig rt env jps h c Q ∧
      ∀ dst tag objs scs k0, c = .alloc dst tag objs scs k0 → OFused progO sig rt env jps h dst tag objs scs k0 Q := by
  induction hev with
  | ret hl hw hq => exact fun _ _ _ _ => ⟨osim_ret hl hw hq, fun _ _ _ _ _ e => by cases e⟩
  | letLit _ ih => exact fun rt hd hc hj => ⟨osim_letLit (ih rt hd hc hj).1, fun _ _ _ _ _ e => by cases e⟩
  | letOp hm he _ ih =>
    exact fun rt hd hc hj => ⟨osim_letOp hm he (ih rt hd hc hj).1, fun _ _ _ _ _ e => by cases e⟩
  | alloc hm hs ha _ ih =>
    refine fun rt hd hc hj => ⟨osim_alloc hm hs ha (ih rt hd hc hj).1, fun _ _ _ _ _ e => ?_⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Code.alloc.inj e
    exact osim_fused hm hs ha (ih rt hd hc hj).1
  | reuse => exact fun _ _ _ _ => ⟨osim_reuse, fun _ _ _ _ _ e => by cases e⟩
  | rcInc hl hi _ ih =>
    exact fun rt hd hc hj => ⟨osim_rcInc hX hl hi (ih rt hd hc hj).1, fun _ _ _ _ _ e => by cases e⟩
  | rcDec hl hD _ ih =>
    intro rt hd hc hj
    simp only [decOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hd
    obtain ⟨hd1, hdk⟩ := hd
    exact ⟨osim_rcDec hl hD (ih rt hdk hc hj).1 (ih rt hdk hc hj).2
      (fun hn => hd1.resolve_left (fun h => h hn)), fun _ _ _ _ _ e => by cases e⟩
  | callInternal hm hf hb _ _ ihb ihk =>
    intro rt hd hc hj
    simp only [callsIn, Bool.and_eq_true] at hc
    obtain ⟨hok, hdb, hcb⟩ := hOK _ _ hf hc.1
    exact ⟨osim_callInternal hDecls hsig hm hf hok hb (ihb _ hdb hcb trivial).1
      (fun v hM hq => (ihk v hM hq rt hd hc.2 hj).1), fun _ _ _ _ _ e => by cases e⟩
  | callExtern hm hf hx _ ihk =>
    intro rt hd hc hj
    simp only [callsIn, Bool.and_eq_true] at hc
    exact ⟨osim_callExtern hDecls hExtEq hX hExt hm hf hx
      (fun v hM hq => (ihk v hM hq rt hd hc.2 hj).1), fun _ _ _ _ _ e => by cases e⟩
  | cases hs hm _ ih =>
    intro rt hd hc hj
    simp only [decOK, callsIn, Bool.and_eq_true] at hd hc
    exact ⟨osim_cases hs hm (ih rt (decOK_branch hd.1 hd.2 hm) (callsIn_branch hc.1 hc.2 hm) hj).1,
      fun _ _ _ _ _ e => by cases e⟩
  | jp _ ih =>
    intro rt hd hc hj
    simp only [decOK, callsIn, Bool.and_eq_true] at hd hc
    exact ⟨osim_jp hd.1 (ih rt hd.2 hc.2 ⟨⟨hc.1, hj⟩, jsCalls_filter _ hj⟩).1, fun _ _ _ _ _ e => by cases e⟩
  | jmp hm hf hb _ ih =>
    intro rt _ _ hj
    have hje := jsCalls_find hj hf
    simp only [JCalls] at hje
    exact ⟨osim_jmp hm hf hb (fun hdb => (ih rt hdb hje.1 ⟨⟨hje.1, hje.2⟩, jsCalls_filter _ hje.2⟩).1),
      fun _ _ _ _ _ e => by cases e⟩
  | guardTrue hg _ ih =>
    intro rt hd hc hj
    simp only [decOK, callsIn, Bool.and_eq_true] at hd hc
    exact ⟨osim_guardTrue hg (ih rt hd.1 hc.1 hj).1, fun _ _ _ _ _ e => by cases e⟩
  | guardFalse hg _ ih =>
    intro rt hd hc hj
    simp only [decOK, callsIn, Bool.and_eq_true] at hd hc
    exact ⟨osim_guardFalse hg (ih rt hd.2 hc.2 hj).1, fun _ _ _ _ _ e => by cases e⟩

end LeanNative.Proofs.Passes.Own
