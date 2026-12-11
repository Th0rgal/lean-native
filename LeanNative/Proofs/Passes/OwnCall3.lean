import LeanNative.Proofs.Passes.OwnCall2

/-!
# Calls (`LeanNative.Proofs.Passes.OwnCall3`)

* `osim_callInternal`: the callee runs on the caller's renaming restricted to what the lent credit
  reaches; its postcondition hands back exactly that credit.
* `osim_callExtern`: under `ExtOwn` (the external-call hypothesis) and `ExtRename 0`.

**The external-call hypothesis.** `ExtOwn sig prog`: whenever an external function (a name with no
declaration) may return in `Q` from a heap satisfying the callee precondition `CallPre` for its
signature and some credit `R`, it may also return in `Q` while honouring the callee postcondition
`OPost` for `R`: RC-faithfulness for `R` plus the result, preservation of every cell `R` reaches,
shaped fields, and a result of the declared kind. Non-vacuity: `OwnPass.extOwn_const`.
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Transform.PerceusReuse (runDecl)

theorem find_run {decls : List Decl} {fn : String} {d : Decl}
    (h : decls.find? (·.name == fn) = some d) :
    (decls.map runDecl).find? (·.name == fn) = some (runDecl d) := by
  rw [List.find?_map]
  have : ((·.name == fn) ∘ runDecl) = (·.name == fn) := rfl
  rw [this, h]; rfl

theorem find_run_none {decls : List Decl} {fn : String}
    (h : decls.find? (·.name == fn) = none) : (decls.map runDecl).find? (·.name == fn) = none := by
  rw [List.find?_map]
  have : ((·.name == fn) ∘ runDecl) = (·.name == fn) := rfl
  rw [this, h]; rfl

/-- **The external-call hypothesis.** -/
def ExtOwn (sig : Sig) (prog : ProgEnv) : Prop :=
  ∀ (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) (R : List Val),
    prog.decls.find? (·.name == fn) = none → prog.extCall fn args h Q →
    CallPre (sig fn args.length).1 args h R →
    prog.extCall fn args h (fun v h' => Q v h' ∧ OPost (sig fn args.length).2 R h v h')

/-- `ρ` restricted to `P`. -/
noncomputable def restrictTo (ρ : AMap) (P : Addr → Prop) : AMap := fun a =>
  @ite _ (P a) (Classical.propDecidable _) (ρ a) none

theorem restrictTo_some {ρ : AMap} {P : Addr → Prop} {a b : Addr} (h : restrictTo ρ P a = some b) :
    P a ∧ ρ a = some b := by
  unfold restrictTo at h
  by_cases hp : P a
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; cases h

theorem restrictTo_of {ρ : AMap} {P : Addr → Prop} {a : Addr} (hp : P a) : restrictTo ρ P a = ρ a := by
  unfold restrictTo; simp only [hp, ↓reduceIte]

theorem osim_callInternal {progR progO : ProgEnv} (hDecls : progO.decls = progR.decls.map runDecl)
    {sig : Sig} (hsig : ∀ fn n d, progR.decls.find? (·.name == fn) = some d →
      sig fn n = (d.params, d.retTy != .obj))
    (hOK : ∀ d ∈ progR.decls, okDecl sig d = true) {rt : Bool} {env : VarEnv} {jps : JPEnv}
    {h : Heap} {dst : VarId} {ty : LNIRType} {fn : String} {args : List VarId} {argVals : List Val}
    {d : Decl} {calleeEnv : VarEnv} {k : Code} {Q Qmid : Val → Heap → Prop}
    (hm : args.mapM env.lookup? = some argVals) (hf : progR.decls.find? (·.name == fn) = some d)
    (hb : bindParamList d.params argVals [] = some calleeEnv)
    (ihb : OMotive progO sig (d.retTy != .obj) calleeEnv [] h d.body Qmid)
    (ihk : ∀ v hMid, Qmid v hMid → OMotive progO sig rt (env.bind dst v) jps hMid k Q) :
    OMotive progO sig rt env jps h (.call dst ty fn args k) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr hd H hE hIR hJR hJ hS
  simp only [okCode, Bool.and_eq_true, List.all_eq_true, hsig fn args.length d hf] at hS
  obtain ⟨⟨hu, -⟩, hS⟩ := hS
  split at hS
  · rename_i S1 hpay
    simp only [Bool.and_eq_true] at hS
    obtain ⟨hbo, hS⟩ := hS
    split at hS
    · rename_i S2 hf2
      obtain ⟨hCP, hF1, hTL, e11, e12⟩ := call_pre hF hpay hm hbo
      have hokd := hOK d (List.mem_of_find?_eq_some hf)
      unfold okDecl at hokd
      split at hokd
      · rename_i Sc hbpc
        have hFc := finv_entry hCP hbpc hb
        have hJc : Sc.2.2 = [] := (bindParams_spec (S := ([], [], [])) ⟨List.nodup_nil,
          fun _ h => absurd h List.not_mem_nil, fun _ _ h => by simp [lk] at h,
          fun _ h => absurd h List.not_mem_nil⟩ hbpc).2.2.1
        obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y hy => not_dead_of_usable (hu y hy)) hm
        obtain ⟨cO, hb', hEc⟩ := bindParamList_rel hvs (envRel_nil ρ) hb
        have hf' : progO.decls.find? (·.name == fn) = some (runDecl d) := by
          rw [hDecls]; exact find_run hf
        have hPc : Pres (R ++ FT S1.2.1 env) h h :=
          pres_refl (rcInv_sub hCP.2.1 (fun a => by simp only [pc_append]; omega))
        have hbody := ihb (S := Sc) (h₀ := h) (ρ₀ := restrictTo ρ (Reach (R ++ FT S1.2.1 env) h))
          (ρr := ρ) (ρ := ρ) (jpsO := []) (ov := (d.params.filter (·.ty == .obj)).map (·.id))
          hFc hPc (fun a b e => (restrictTo_some e).2) (rangeSub_refl ρ) (fun a b e => (restrictTo_some e).1)
          H (envRel_mono (aext_refl ρ) (fun x hx => by simp at hx) hEc)
          (fun x b hx => inRange_of_rel hEc (by simp) hx) trivial (by rw [hJc]; trivial) hokd
        refine .callInternal hm' hf' hb' hbody ?_
        rintro w hMid ⟨ρ', hA, hRS, v, hR', ⟨hq, hpost⟩, hv, H'⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := after_call (rt := rt) (jps := jps) hF hF1 hTL e11 e12
          hf2 hP h0 hr hd hE hIR hJR hJ (fun a b hra hab => hA a b (by rw [restrictTo_of hra]; exact hab))
          hRS hpost hv
        exact ihk v hR' hq a1 a2 a3 a4 a5 H' a6 a7 a8 a9 hS
      · cases hokd
    · cases hS
  · cases hS

theorem osim_callExtern {progR progO : ProgEnv} (hDecls : progO.decls = progR.decls.map runDecl)
    (hExtEq : progO.extCall = progR.extCall) (hX : ExtRename 0 progO) {sig : Sig}
    (hExt : ExtOwn sig progR) {rt : Bool} {env : VarEnv} {jps : JPEnv}
    {h : Heap} {dst : VarId} {ty : LNIRType} {fn : String} {args : List VarId} {argVals : List Val}
    {k : Code} {Q Qmid : Val → Heap → Prop}
    (hm : args.mapM env.lookup? = some argVals) (hf : progR.decls.find? (·.name == fn) = none)
    (hx : progR.extCall fn argVals h Qmid)
    (ihk : ∀ v hMid, Qmid v hMid → OMotive progO sig rt (env.bind dst v) jps hMid k Q) :
    OMotive progO sig rt env jps h (.call dst ty fn args k) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr hd H hE hIR hJR hJ hS
  simp only [okCode, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨hu, -⟩, hS⟩ := hS
  split at hS
  · rename_i S1 hpay
    simp only [Bool.and_eq_true] at hS
    obtain ⟨hbo, hS⟩ := hS
    split at hS
    · rename_i S2 hf2
      obtain ⟨hCP, hF1, hTL, e11, e12⟩ := call_pre hF hpay hm hbo
      have hlen : args.length = argVals.length := mapM_length' hm
      rw [hlen] at hCP hf2
      have hx' := hExt fn argVals h Qmid _ hf hx hCP
      rw [← hExtEq] at hx'
      obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (fun y hy => not_dead_of_usable (hu y hy)) hm
      have hf' : progO.decls.find? (·.name == fn) = none := by rw [hDecls]; exact find_run_none hf
      refine .callExtern hm' hf' (hX fn argVals ws h hO ρ _ hx' H hvs) ?_
      rintro w hMid ⟨ρ', hA, v, hR', ⟨hq, hpost⟩, hv, H'⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := after_call (rt := rt) (jps := jps) hF hF1 hTL e11 e12
        hf2 hP h0 hr hd hE hIR hJR hJ (fun a b _ hab => hA a b hab) (rangeSub_of_aext hA) hpost hv
      exact ihk v hR' hq a1 a2 a3 a4 a5 H' a6 a7 a8 a9 hS
    · cases hS
  · cases hS

end LeanNative.Proofs.Passes.Own
