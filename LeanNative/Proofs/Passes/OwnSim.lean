import LeanNative.Proofs.Passes.OwnCall3

/-!
# The ownership simulation (`LeanNative.Proofs.Passes.OwnSim`)

`perceus_osim`: every reference evaluation of a `decOK` code is simulated by the Perceus output,
for every checked static state, under the call hypotheses (`ExtOwn`, `ExtRename 0`).
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Transform.PerceusReuse (runDecl)

theorem decOKAlts_mem : ∀ {alts : List (Alt Code)}, decOKAlts alts = true → ∀ a ∈ alts, decOK (altBody a) = true
  | [], _, _, ha => absurd ha List.not_mem_nil
  | b :: r, h, a, ha => by
    cases b <;> simp only [decOKAlts, Bool.and_eq_true] at h <;>
      rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact decOKAlts_mem h.2 a ha
    · exact h.1
    · exact decOKAlts_mem h.2 a ha

theorem decOK_branch {sv : Val} {h : Heap} {env env' : VarEnv} {alts : List (Alt Code)} {d : Option Code}
    {br : Code} (hA : decOKAlts alts = true) (hD : decOKOpt d = true)
    (hM : matchCases sv h env alts d = some (env', br)) : decOK br = true := by
  rcases matchCases_ref hM with ⟨rfl, -⟩ | ⟨a, ha, rfl, -⟩
  · simpa [decOKOpt] using hD
  · exact decOKAlts_mem hA a ha

/-- The reference program never contains `reuse`, so the checker rejects it. -/
theorem osim_reuse {progO : ProgEnv} {sig : Sig} {rt : Bool} {env : VarEnv} {jps : JPEnv} {h : Heap}
    {dst slot : VarId} {tag : Nat} {objs : List VarId} {scs : List (VarId × ScalarTy)} {k : Code}
    {Q : Val → Heap → Prop} : OMotive progO sig rt env jps h (.reuse dst slot tag objs scs k) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr hd H hE hIR hJR hJ hS
  simp [okCode] at hS

/-- **The ownership simulation.** -/
theorem perceus_osim {progR progO : ProgEnv} (hDecls : progO.decls = progR.decls.map runDecl)
    (hExtEq : progO.extCall = progR.extCall) (hX : ExtRename 0 progO) {sig : Sig}
    (hsig : ∀ fn n d, progR.decls.find? (·.name == fn) = some d → sig fn n = (d.params, d.retTy != .obj))
    (hOK : ∀ d ∈ progR.decls, okDecl sig d = true ∧ decOK d.body = true) (hExt : ExtOwn sig progR)
    {env : VarEnv} {jps : JPEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hev : OmniEval progR env jps h c Q) :
    ∀ rt, decOK c = true → OMotive progO sig rt env jps h c Q ∧
      ∀ dst tag objs scs k0, c = .alloc dst tag objs scs k0 → OFused progO sig rt env jps h dst tag objs scs k0 Q := by
  induction hev with
  | ret hl hw hq => exact fun _ _ => ⟨osim_ret hl hw hq, fun _ _ _ _ _ e => by cases e⟩
  | letLit _ ih => exact fun rt hd => ⟨osim_letLit (ih rt hd).1, fun _ _ _ _ _ e => by cases e⟩
  | letOp hm he _ ih => exact fun rt hd => ⟨osim_letOp hm he (ih rt hd).1, fun _ _ _ _ _ e => by cases e⟩
  | alloc hm hs ha _ ih =>
    refine fun rt hd => ⟨osim_alloc hm hs ha (ih rt hd).1, fun _ _ _ _ _ e => ?_⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Code.alloc.inj e
    exact osim_fused hm hs ha (ih rt hd).1
  | reuse => exact fun _ _ => ⟨osim_reuse, fun _ _ _ _ _ e => by cases e⟩
  | rcInc hl hi _ ih => exact fun rt hd => ⟨osim_rcInc hX hl hi (ih rt hd).1, fun _ _ _ _ _ e => by cases e⟩
  | rcDec hl hD _ ih =>
    intro rt hd
    simp only [decOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hd
    obtain ⟨hd1, hdk⟩ := hd
    exact ⟨osim_rcDec hl hD (ih rt hdk).1 (ih rt hdk).2
      (fun hn => hd1.resolve_left (fun h => h hn)), fun _ _ _ _ _ e => by cases e⟩
  | callInternal hm hf hb _ _ ihb ihk =>
    intro rt hd
    obtain ⟨hok, hdb⟩ := hOK _ (List.mem_of_find?_eq_some hf)
    exact ⟨osim_callInternal hDecls hsig (fun d hd => (hOK d hd).1) hm hf hb (ihb _ hdb).1
      (fun v hM hq => (ihk v hM hq rt hd).1), fun _ _ _ _ _ e => by cases e⟩
  | callExtern hm hf hx _ ihk =>
    exact fun rt hd => ⟨osim_callExtern hDecls hExtEq hX hExt hm hf hx
      (fun v hM hq => (ihk v hM hq rt hd).1), fun _ _ _ _ _ e => by cases e⟩
  | cases hs hm _ ih =>
    intro rt hd
    simp only [decOK, Bool.and_eq_true] at hd
    exact ⟨osim_cases hs hm (ih rt (decOK_branch hd.1 hd.2 hm)).1, fun _ _ _ _ _ e => by cases e⟩
  | jp _ ih =>
    intro rt hd
    simp only [decOK, Bool.and_eq_true] at hd
    exact ⟨osim_jp hd.1 (ih rt hd.2).1, fun _ _ _ _ _ e => by cases e⟩
  | jmp hm hf hb _ ih =>
    exact fun rt _ => ⟨osim_jmp hm hf hb (fun hdb => (ih rt hdb).1), fun _ _ _ _ _ e => by cases e⟩
  | guardTrue hg _ ih =>
    intro rt hd
    simp only [decOK, Bool.and_eq_true] at hd
    exact ⟨osim_guardTrue hg (ih rt hd.1).1, fun _ _ _ _ _ e => by cases e⟩
  | guardFalse hg _ ih =>
    intro rt hd
    simp only [decOK, Bool.and_eq_true] at hd
    exact ⟨osim_guardFalse hg (ih rt hd.2).1, fun _ _ _ _ _ e => by cases e⟩

end LeanNative.Proofs.Passes.Own
