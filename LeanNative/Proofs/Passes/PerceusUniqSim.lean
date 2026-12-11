import LeanNative.Proofs.Passes.PerceusUniqStep
import LeanNative.Proofs.Passes.PerceusSim

/-!
# The Perceus simulation with reuse fusion (`LeanNative.Proofs.Passes.PerceusUniqSim`)

`perceus_usim`: on code in the `LocalUnique` fragment, every reference evaluation is matched by an
evaluation of `perceusCode ov c`, **including fused `rcDec slot 1; alloc` sites**, for an
address-insensitive oracle.

Invariants beyond `perceus_sim`:

* a dead set `D` of variables that the remaining code never uses (fused slots dangle in the
  reference run and point to the reused cell in the optimized run);
* `UInv`: every tracked variable `x ∈ U` holds `.ptr a`, and nothing else related refers to `a`;
* the postcondition is lifted along the call's base map `ρ₀`. A fusion drops `a` from the
  renaming (`fuseMap`), which still extends `ρ₀`.

The fused step is the second conjunct (the "pending" form for an `alloc` right after the
reference's `rcDec`), so that the induction hypothesis of the `alloc` is available at the
`rcDec`. Borrow cancellation runs on `cleanEnv D envO` and is transported back with
`omniEval_rename`.
-/

namespace LeanNative.Proofs.Passes.PerceusUniq

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.PerceusFrag

/-- **The fused Perceus simulation** on `LocalUnique` code, for an address-insensitive oracle. -/
theorem perceus_usim {n₀ : Nat} {progR progO : ProgEnv}
    (hDecls : progO.decls = progR.decls.map runDecl)
    (hLU : ∀ d ∈ progR.decls, luCode (initObjs d) [] d.body = true)
    (hExtEq : progO.extCall = progR.extCall) (hX : ExtRename n₀ progO)
    {envR : VarEnv} {jpsR : JPEnv} {hR : Heap} {c : Code} {Q : Val → Heap → Prop}
    (hEv : OmniEval progR envR jpsR hR c Q) :
    (∀ {ρ₀ ρ : AMap} {hO : Heap} {envO : VarEnv} {jpsO : JPEnv} {ov U D : List VarId},
      AExt ρ₀ ρ → HeapRel n₀ ρ hR hO → EnvRel ρ D envR envO → (∀ x ∈ D, c.usesVar x = false) →
      UJpsRel ρ jpsR jpsO → luCode ov U c = true → UInv n₀ ρ₀ ρ D U envR envO jpsR jpsO hR →
      OmniEval progO envO jpsO hO (perceusCode ov c) (Lift n₀ ρ₀ Q)) ∧
    (∀ {dst : VarId} {tag : Nat} {objs : List VarId} {scs : List (VarId × ScalarTy)} {k0 : Code},
      c = .alloc dst tag objs scs k0 →
      ∀ {ρ₀ ρ : AMap} {hR0 hO : Heap} {envO : VarEnv} {jpsO : JPEnv} {ov U D : List VarId}
        {slot : VarId} {a b : Addr},
      AExt ρ₀ ρ → HeapRel n₀ ρ hR0 hO → heapRcDec hR0 (.ptr a) 1 = some hR → ρ a = some b →
      n₀ ≤ a → ρ₀ a = none → CellAvoid hR0 a → envO.lookup? slot = some (.ptr b) →
      EnvRel (eraseA ρ a) (slot :: D) envR envO → (∀ x ∈ D, c.usesVar x = false) →
      UJpsRel (eraseA ρ a) jpsR jpsO → fusedOK U slot c = true → luCode ov [] c = true →
      OmniEval progO envO jpsO hO
        (.reuse dst slot tag objs scs (perceusCode (setVarType ov dst .obj) k0)) (Lift n₀ ρ₀ Q)) := by
  induction hEv with
  | @ret env jps h x v Q hl hw hq =>
    refine ⟨?_, by intro _ _ _ _ _ e; cases e⟩
    intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU _ _ _
    have hx : x ∉ D := fun hm => by have := hU x hm; simp [Code.usesVar] at this
    obtain ⟨w, hlw, hv⟩ := envRel_lookup hE hx hl
    exact .ret hlw ((valWellFormed_rel H hv).trans hw) ⟨ρ, h0, v, h, hq, hv, H⟩
  | @letLit env jps h dst ty lit k Q _ ih =>
    refine ⟨?_, by intro _ _ _ _ _ e; cases e⟩
    intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU hJ hS hI
    simp only [luCode] at hS
    refine .letLit (ih.1 h0 H (envRel_bind dst (valRel_refl_nonptr (evalLit_ne_ptr lit)) hE) ?_ hJ hS
      (uinv_bind hI dst (fun x hx => ⟨(drop_sub hx).1, by simpa using (drop_sub hx).2⟩)
        (fun _ _ _ _ => valRel_refl_nonptr (evalLit_ne_ptr lit))))
    exact uses_filter hU (fun x hx hxd => by
      simp [Code.usesVar] at hx; exact hx (fun e => hxd e.symm))
  | @letOp env jps h dst ty op args argVals v k Q hm he _ ih =>
    refine ⟨?_, by intro _ _ _ _ _ e; cases e⟩
    intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU hJ hS hI
    simp only [luCode] at hS
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    obtain ⟨w, he', hv⟩ := evalPrimOp_rel H hvs he
    refine .letOp hm' he' (ih.1 h0 H (envRel_bind dst hv hE) ?_ hJ hS ?_)
    · exact uses_filter hU (fun x hx hxd => by
        simp [Code.usesVar] at hx; exact hx.2 (fun e => hxd e.symm))
    · refine uinv_bind hI dst (fun x hx => ⟨(drop_sub hx).1, ?_⟩) (fun x hx a hla => ?_)
      · have := (drop_sub hx).2
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
        exact this.2
      · obtain ⟨hxU, hp⟩ := drop_sub hx
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff] at hp
        obtain ⟨a', hla', hxD, -, -, hEa, -, hCA⟩ := hI x hxU
        rw [hla] at hla'; cases hla'
        refine valRel_eraseA hv (evalPrimOp_avoid hCA (fun hc u hu => ?_) he)
        have hxa : x ∉ args := by
          rcases hp.1 with h1 | h1
          · subst hc; exact absurd h1 (by decide)
          · simpa using h1
        obtain ⟨ws', -, hvs'⟩ := mapM_rel hEa (fun y hy hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hxa hy
          · exact hargs y hy hm) hm
        exact fun e => ptr_not_mem_of_valsRel_eraseA hvs' (e ▸ hu)
  | @alloc env jps h h' dst tag objs scalars objVals scPairs v k Q hm hs ha _ ih =>
    have huse : ∀ {D : List VarId}, (∀ x ∈ D, (Code.alloc dst tag objs scalars k).usesVar x = false) →
        ∀ x ∈ D, x ≠ dst → k.usesVar x = false := fun hU x hx hxd => by
      have := hU x hx
      simp [Code.usesVar] at this
      exact this.2 (fun e => hxd e.symm)
    have hobjsD : ∀ {D : List VarId}, (∀ x ∈ D, (Code.alloc dst tag objs scalars k).usesVar x = false) →
        ∀ y ∈ objs, y ∉ D := fun hU y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    have hscsD : ∀ {D : List VarId}, (∀ x ∈ D, (Code.alloc dst tag objs scalars k).usesVar x = false) →
        ∀ p ∈ scalars, p.1 ∉ D := fun hU p hp hD => by
      have := hU p.1 hD
      simp only [Code.usesVar, Bool.or_eq_false_iff, List.any_eq_false] at this
      exact this.1.2 p hp (by simp)
    obtain ⟨hwf, rfl, rfl⟩ := heapAlloc_eq ha
    constructor
    · intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU hJ hS hI
      simp only [luCode] at hS
      obtain ⟨ws, hm', hvs⟩ := mapM_rel hE (hobjsD hU) hm
      have hs' := scalars_rel hE (hscsD hU) hs
      obtain ⟨w, hO', ha', hext, hv, H'⟩ := heapAlloc_rel H hvs ha
      have hnR := rho_next_none H
      refine .alloc hm' hs' ha' (ih.1 (aext_trans h0 hext) H' (envRel_bind dst hv
        (envRel_mono hext (fun _ hm => hm) hE)) (fun x hx => huse hU x (List.mem_filter.mp hx).1
          (by have := (List.mem_filter.mp hx).2; simpa using this)) (ujpsRel_mono hext hJ) hS ?_)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨h.nextAddr, by rw [AiPccJoinProofs.lookup_bind]; simp, fun hm => by simp at hm,
          H.n0R, ?_, ?_, ujpsRel_mono (aext_eraseA_alloc hnR) hJ, cellAvoid_alloc_fresh H hvs⟩
        · cases hc : ρ₀ h.nextAddr with
          | none => rfl
          | some b' => rw [h0 _ _ hc] at hnR; cases hnR
        · exact envRel_bind_skip (envRel_mono (aext_eraseA_alloc hnR) (fun _ hm => hm) hE) x _ _
            List.mem_cons_self (fun y hy hm => hy (List.mem_cons_of_mem _ (List.mem_filter.mpr
              ⟨hm, bne_iff_ne.mpr (fun e => hy (e ▸ List.mem_cons_self))⟩)))
      · obtain ⟨hxU, hp⟩ := drop_sub hx
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hp
        obtain ⟨⟨hpo, -⟩, hxd⟩ := hp
        have hxo : x ∉ objs := by simpa using hpo
        obtain ⟨a, hla, hxD, hna, h0a, hEa, hJa, hCA⟩ := hI x hxU
        have hext' : AExt (eraseA ρ a) (eraseA (allocMap ρ h.nextAddr hO.nextAddr) a) :=
          aext_eraseA_alloc' hnR
        obtain ⟨ws2, hm2, hvs2⟩ := mapM_rel hEa (fun y hy hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hxo hy
          · exact hobjsD hU y hy hm) hm
        have hN : h.nextAddr ≠ a := by
          obtain ⟨w', -, hv'⟩ := envRel_lookup hE hxD hla
          obtain ⟨b', hb', -⟩ := hv'
          intro e; subst e; exact Nat.lt_irrefl _ (H.bound _ _ hb').1
        refine ⟨a, ?_, fun hm => hxD (List.mem_filter.mp hm).1, hna, h0a, ?_,
          ujpsRel_mono hext' hJa, cellAvoid_alloc_other hCA (ptr_not_mem_of_valsRel_eraseA hvs2) _⟩
        · rw [AiPccJoinProofs.lookup_bind]; simp only [hxd, ↓reduceIte]; exact hla
        · have hv' : ValRel (eraseA (allocMap ρ h.nextAddr hO.nextAddr) a) (.ptr h.nextAddr) w := by
            obtain ⟨b', hb', rfl⟩ := hv
            exact ⟨b', by simp [eraseA, hN, hb'], rfl⟩
          refine envRel_mono (aext_refl _) (fun y hy => ?_) (envRel_bind dst hv'
            (envRel_mono hext' (fun _ hm => hm) hEa))
          obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
          rcases List.mem_cons.mp hy1 with rfl | hy1
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hy1, hy2⟩)
    · intro dst' tag' objs' scs' k0' e
      cases e
      intro ρ₀ ρ hR0 hO envO jpsO ov U D slot a b h0 H hDec hab hna h0a hCA hslO hEa hU hJa hF hS
      simp only [fusedOK, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hF
      obtain ⟨⟨⟨⟨-, hso⟩, hss⟩, hds⟩, hks⟩ := hF
      simp only [luCode] at hS
      have hobjs : ∀ y ∈ objs, y ∉ slot :: D := fun y hy hm => by
        rcases List.mem_cons.mp hm with rfl | hm
        · simp [hy] at hso
        · exact hobjsD hU y hy hm
      have hscs : ∀ p ∈ scalars, p.1 ∉ slot :: D := fun p hp hm => by
        rcases List.mem_cons.mp hm with e | hm
        · simp only [List.any_eq_false, beq_iff_eq] at hss; exact hss p hp e
        · exact hscsD hU p hp hm
      obtain ⟨ws, hm', hvs⟩ := mapM_rel hEa hobjs hm
      have hs' := scalars_rel hEa hscs hs
      obtain ⟨ρ', w, hO', hreuse, hv, H', hext, hvp, hnR, hn0, hCA'⟩ :=
        fused_step H hab hna hCA hDec hvs ha
      have hext2 : AExt (eraseA ρ a) ρ' := aext_trans hext (aext_eraseA _ _)
      refine .reuse hslO hm' hs' hreuse (ih.1 (U := [dst]) (fun c d hc => hext2 c d (by
          have e : c ≠ a := fun e => by rw [e, h0a] at hc; cases hc
          simp [eraseA, e, h0 c d hc])) H' (envRel_bind dst hv
        (envRel_mono hext2 (fun _ hm => hm) hEa)) ?_ (ujpsRel_mono hext2 hJa) hS ?_)
      · intro x hx
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
        have h2' : x ≠ dst := by simpa using h2
        rcases List.mem_cons.mp h1 with rfl | h1
        · exact hks
        · exact huse hU x h1 h2'
      · intro x hx
        rw [List.mem_singleton] at hx; subst hx
        refine ⟨h.nextAddr, by rw [AiPccJoinProofs.lookup_bind]; simp, fun hm => by simp at hm, hn0,
          ?_, envRel_bind_skip (envRel_mono hext (fun _ hm => hm) hEa) x _ _ List.mem_cons_self
            (fun y hy hm => hy (List.mem_cons_of_mem _ (List.mem_filter.mpr
              ⟨hm, bne_iff_ne.mpr (fun e => hy (e ▸ List.mem_cons_self))⟩))),
          ujpsRel_mono hext hJa, hCA'⟩
        cases hc : ρ₀ h.nextAddr with
        | none => rfl
        | some b' => rw [h0 _ _ hc] at hnR; cases hnR
  | @reuse env jps h h' dst slot slotVal tag objs scalars objVals scPairs v k Q hsl hm hs ha _ ih =>
    refine ⟨?_, by intro _ _ _ _ _ e; cases e⟩
    intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU hJ hS _
    simp only [luCode] at hS
    have hslot : slot ∉ D := fun hD => by have := hU slot hD; simp [Code.usesVar] at this
    have hobjs : ∀ y ∈ objs, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    have hscs : ∀ p ∈ scalars, p.1 ∉ D := fun p hp hD => by
      have := hU p.1 hD
      simp only [Code.usesVar, Bool.or_eq_false_iff, List.any_eq_false] at this
      exact this.1.2 p hp (by simp)
    obtain ⟨sw, hsl', hsv⟩ := envRel_lookup hE hslot hsl
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hobjs hm
    have hs' := scalars_rel hE hscs hs
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapReuse_rel H hsv hvs ha
    refine .reuse hsl' hm' hs' ha' (ih.1 (aext_trans h0 hext) H' (envRel_bind dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) ?_ (ujpsRel_mono hext hJ) hS (uinv_nil _ _ _ _ _ _ _ _ _))
    exact uses_filter hU (fun x hx hxd => by
      simp [Code.usesVar] at hx; exact hx.2 (fun e => hxd e.symm))
  | @rcInc env jps h h' src v n k Q hl hi _ ih =>
    refine ⟨?_, by intro _ _ _ _ _ e; cases e⟩
    intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU hJ hS hI
    have hsrc : src ∉ D := fun hD => by have := hU src hD; simp [Code.usesVar] at this
    have hUk : ∀ x ∈ D, k.usesVar x = false := fun x hx => by
      have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2
    simp only [luCode] at hS
    rw [perceusCode_rcInc]
    by_cases hn : n = 0
    · subst hn
      obtain rfl := PerceusRC.heapRcInc_zero hi
      exact ih.1 h0 H hE hUk hJ hS
        (uinv_heap hI (objsSub_refl _) (fun x hx => (drop_sub hx).1) (fun _ _ h => h))
    · have hn' : (n == 0) = false := by simpa using hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w, hl', hv⟩ := envRel_lookup hE hsrc hl
      obtain ⟨hO', hi', H'⟩ := heapRcInc_rel H hv hi
      have hb : ∀ a b, ρ a = some b → b < hO.nextAddr := fun a b e => (H.bound a b e).2
      have hin := ih.1 (envO := cleanEnv D envO) h0 H' (envRel_clean hE) hUk hJ hS
        (uinv_heap hI (heapRcInc_objsSub hi) (fun x hx => (drop_sub hx).1)
          (fun _ _ hEx => envRel_clean' hEx (fun y hy => List.mem_cons_of_mem _ hy)))
      have hl'' : (cleanEnv D envO).lookup? src = some w := by
        rw [lookup_cleanEnv]; simp only [hsrc, ↓reduceIte]; exact hl'
      have hinc := incOut_eval hX hn hl'' hi' (heapRel_self H) (envRel_clean_self hb hE)
        (ujpsRel_self hb hJ) hin
      exact OmniEval.mono (omniEval_rename hX hinc (heapRel_self H) (envRel_clean_to hb hE)
        (fun x hx => incOut_usesVar (fun e : src = x => hsrc (e ▸ hx)) n (perceusCode_usesVar x ov k (hUk x hx)))
        (ujpsRel_self hb hJ)) (fun _ _ hq => lift_orLift (fun a b e => hb a b (h0 a b e)) hq)
  | @rcDec env jps h h' src v n k Q hl hi _ ih =>
    refine ⟨?_, by intro _ _ _ _ _ e; cases e⟩
    intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU hJ hS hI
    have hsrc : src ∉ D := fun hD => by have := hU src hD; simp [Code.usesVar] at this
    have hUk : ∀ x ∈ D, k.usesVar x = false := fun x hx => by
      have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2
    obtain ⟨w, hl', hv⟩ := envRel_lookup hE hsrc hl
    simp only [luCode] at hS
    by_cases hfu : fuses ov src n (perceusCode ov k) = true
    · simp only [hfu, ↓reduceIte, Bool.and_eq_true] at hS
      obtain ⟨hF, hS⟩ := hS
      cases k with
      | alloc dst tag objs scs k0 =>
        have hn : n = 1 := by
          simp only [perceusCode, fuses, Bool.and_eq_true, beq_iff_eq] at hfu; exact hfu.1.1
        subst hn
        rw [perceusCode_fused hfu]
        have hsU : src ∈ U := by
          simp only [fusedOK, Bool.and_eq_true, List.contains_iff_mem] at hF; exact hF.1.1.1.1
        obtain ⟨a, hla, -, hna, h0a, hEa, hJa, hCA⟩ := hI src hsU
        rw [hla] at hl; cases hl
        obtain ⟨b, hab, rfl⟩ := hv
        exact ih.2 rfl h0 H hi hab hna h0a hCA hl' hEa hUk hJa hF hS
      | _ => simp [fusedOK] at hF
    · have hnf : noFuseSite ov src n (perceusCode ov k) = true := by simp [noFuseSite, hfu]
      simp only [hfu, Bool.false_eq_true, ↓reduceIte] at hS
      rw [perceusCode_rcDec_noFuse hnf]
      have hI' := uinv_heap (U' := drop U (· == src)) hI (heapRcDec_objsSub hi)
        (fun x hx => (drop_sub hx).1) (fun _ _ h => h)
      by_cases hn : n = 0
      · subst hn
        obtain rfl := PerceusRC.heapRcDec_zero hi
        exact ih.1 h0 H hE hUk hJ hS hI'
      · have hn' : (n == 0) = false := by simpa using hn
        simp only [hn', Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hO', hi', H'⟩ := heapRcDec_rel H hv hi
        exact .rcDec hl' hi' (ih.1 h0 H' hE hUk hJ hS hI')
  | @callInternal env jps h dst ty fn args argVals d calleeEnv k Q Qmid hm hf hb _ _ ihb ihk =>
    refine ⟨?_, by intro _ _ _ _ _ e; cases e⟩
    intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU hJ hS _
    simp only [luCode] at hS
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    obtain ⟨cO, hb', hEc⟩ := bindParamList_rel hvs (envRel_nil ρ) hb
    have hf' : progO.decls.find? (·.name == fn) = some (runDecl d) := by
      rw [hDecls]; exact find_runDecl hf
    refine .callInternal hm' hf' hb' (ihb.1 (aext_refl ρ) H hEc (fun x hx => by simp at hx) trivial
      (hLU d (List.mem_of_find?_eq_some hf)) (uinv_nil _ _ _ _ _ _ _ _ _)) ?_
    intro w hMid ⟨ρ', hext, v, hR', hq, hv, H'⟩
    refine (ihk v hR' hq).1 (aext_trans h0 hext) H' (envRel_bind dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) ?_ (ujpsRel_mono hext hJ) hS (uinv_nil _ _ _ _ _ _ _ _ _)
    exact uses_filter hU (fun x hx hxd => by
      simp [Code.usesVar] at hx; exact hx.2 (fun e => hxd e.symm))
  | @callExtern env jps h dst ty fn args argVals k Q Qmid hm hf hx _ ihk =>
    refine ⟨?_, by intro _ _ _ _ _ e; cases e⟩
    intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU hJ hS _
    simp only [luCode] at hS
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    have hf' : progO.decls.find? (·.name == fn) = none := by
      rw [hDecls]; exact find_runDecl_none hf
    rw [← hExtEq] at hx
    refine .callExtern hm' hf' (hX fn argVals ws h hO ρ Qmid hx H hvs) ?_
    intro w hMid ⟨ρ', hext, v, hR', hq, hv, H'⟩
    refine (ihk v hR' hq).1 (aext_trans h0 hext) H' (envRel_bind dst hv
      (envRel_mono hext (fun _ hm => hm) hE)) ?_ (ujpsRel_mono hext hJ) hS (uinv_nil _ _ _ _ _ _ _ _ _)
    exact uses_filter hU (fun x hx hxd => by
      simp [Code.usesVar] at hx; exact hx.2 (fun e => hxd e.symm))
  | @cases env jps h scrut scrutVal alts default? env' branch Q hl hmc _ ih =>
    refine ⟨?_, by intro _ _ _ _ _ e; cases e⟩
    intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU hJ hS _
    simp only [luCode, Bool.and_eq_true] at hS
    have hsc : scrut ∉ D := fun hD => by
      have := hU scrut hD; unfold Code.usesVar at this; simp at this
    obtain ⟨sw, hl', hsv⟩ := envRel_lookup hE hsc hl
    obtain ⟨envO', br', hmc', hor⟩ := matchCases_rel H hE hsv
      (fun a a' => a' = perceusAlt ov a ∧ a ∈ alts)
      (fun c c' => c' = perceusCode ov c ∧ default? = some c)
      (dO := perceusOpt ov default?) (altsRel_perceus ov alts)
      (fun c hc => ⟨perceusCode ov c, by rw [hc]; rfl, rfl, hc⟩) hmc
    refine .cases hl' hmc' ?_
    rcases hor with ⟨a, a', -, ⟨rfl, hmem⟩, rfl, rfl, hE'⟩ | ⟨⟨rfl, hd⟩, hE'⟩
    · rw [altBody_perceusAlt]
      refine ih.1 h0 H hE' ?_ hJ (luAltList_mem hS.1 hmem) (uinv_nil _ _ _ _ _ _ _ _ _)
      intro x hx
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
      have := hU x h1
      unfold Code.usesVar at this
      simp only [Bool.or_eq_false_iff] at this
      exact usesVarAlt_body (usesVarAltList_mem this.1.2 hmem) h2
    · subst hd
      refine ih.1 h0 H hE' ?_ hJ hS.2 (uinv_nil _ _ _ _ _ _ _ _ _)
      intro x hx
      have := hU x hx
      unfold Code.usesVar at this
      simp only [Bool.or_eq_false_iff] at this
      exact this.2
  | @jp env jps h id params body k Q _ ih =>
    refine ⟨?_, by intro _ _ _ _ _ e; cases e⟩
    intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU hJ hS _
    simp only [luCode, Bool.and_eq_true] at hS
    refine .jp (ih.1 h0 H hE (fun x hx => by
      have := hU x hx; simp only [Code.usesVar, Bool.or_eq_false_iff] at this; exact this.2)
      ⟨⟨rfl, rfl, hJ, ⟨D, hE, fun x hx hn => ?_⟩, _, rfl, hS.1⟩, ujpsRel_filter id hJ⟩ hS.2
      (uinv_nil _ _ _ _ _ _ _ _ _))
    have := hU x hx
    have hn' : params.any (·.id == x) = false := by
      simpa [List.contains_map] using hn
    simp only [Code.usesVar, hn', Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at this
    exact this.1
  | @jmp env jps h id args argVals params capEnv capJps body env' Q hm hf hb _ ih =>
    refine ⟨?_, by intro _ _ _ _ _ e; cases e⟩
    intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU hJ _ _
    have hargs : ∀ y ∈ args, y ∉ D := fun y hy hD => by
      have := hU y hD; simp [Code.usesVar, hy] at this
    obtain ⟨ws, hm', hvs⟩ := mapM_rel hE hargs hm
    obtain ⟨⟨i', ps', capO, cjO, bO⟩, hf', hrel⟩ := ujpsRel_find id hJ hf
    simp only [UJPRel] at hrel
    obtain ⟨rfl, rfl, hJc, ⟨Dc, hEc, hUc⟩, ovb, rfl, hSb⟩ := hrel
    obtain ⟨envO', hb', hE'⟩ := bindParamList_rel hvs hEc hb
    refine .jmp hm' hf' hb' (ih.1 h0 H hE' (fun x hx => ?_)
      ⟨⟨rfl, rfl, hJc, ⟨Dc, hEc, hUc⟩, ovb, rfl, hSb⟩, ujpsRel_filter id hJc⟩ hSb
      (uinv_nil _ _ _ _ _ _ _ _ _))
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    exact hUc x h1 h2
  | @guardTrue env jps h cond fast refFallback Q hg _ ih =>
    refine ⟨?_, by intro _ _ _ _ _ e; cases e⟩
    intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU hJ hS _
    simp only [luCode, Bool.and_eq_true] at hS
    have hrv : ∀ x ∈ cond.readVars, x ∉ D := fun x hx hD => by
      have := hU x hD; simp [Code.usesVar, hx] at this
    refine .guardTrue ((evalGuard_rel H hE cond hrv).trans hg) (ih.1 h0 H hE (fun x hx => ?_) hJ hS.1
      (uinv_nil _ _ _ _ _ _ _ _ _))
    have := hU x hx
    simp only [Code.usesVar, Bool.or_eq_false_iff] at this
    exact this.1.2
  | @guardFalse env jps h cond fast refFallback Q hg _ ih =>
    refine ⟨?_, by intro _ _ _ _ _ e; cases e⟩
    intro ρ₀ ρ hO envO jpsO ov U D h0 H hE hU hJ hS _
    simp only [luCode, Bool.and_eq_true] at hS
    have hrv : ∀ x ∈ cond.readVars, x ∉ D := fun x hx hD => by
      have := hU x hD; simp [Code.usesVar, hx] at this
    refine .guardFalse ((evalGuard_rel H hE cond hrv).trans hg) (ih.1 h0 H hE (fun x hx => ?_) hJ hS.2
      (uinv_nil _ _ _ _ _ _ _ _ _))
    have := hU x hx
    simp only [Code.usesVar, Bool.or_eq_false_iff] at this
    exact this.2

end LeanNative.Proofs.Passes.PerceusUniq
