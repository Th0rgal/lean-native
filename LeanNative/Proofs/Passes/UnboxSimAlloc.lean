import LeanNative.Proofs.Passes.UnboxSimOps
import LeanNative.Proofs.Passes.UnboxElimSound

/-!
# UnboxScalarTuple simulation: `alloc` and `reuse` (`LeanNative.Proofs.Passes.UnboxSimAlloc`)

`sim_alloc`: the simulation step for `alloc`, including dead-tuple elimination: the optimized
program allocates a ghost copy of the tuple (`heapAlloc_rel'`), the continuation is simulated
from there, and Lemma E (`elim_sound`) removes the ghost under the explicit oracle hypothesis
`ExtRename`. `sim_reuse`: the simulation step for `reuse`.
-/

namespace LeanNative.Proofs.Passes.UnboxSim

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.UnboxScalarTuple
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.UnboxElim
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-! ## Variables of the eliminated code -/

theorem usesVar_foldr_rcDec_mem {o : VarId} (k : Code) :
    ∀ (objs : List VarId), o ∈ objs → (objs.foldr (fun oi acc => Code.rcDec oi 1 acc) k).usesVar o = true
  | [], ho => by simp at ho
  | x :: xs, ho => by
    simp only [List.foldr_cons, Code.usesVar, Bool.or_eq_true, beq_iff_eq]
    rcases List.mem_cons.mp ho with rfl | ho
    · exact .inl rfl
    · exact .inr (usesVar_foldr_rcDec_mem k xs ho)

theorem elim_uses_obj {t : VarId} {objs : List VarId} {o : VarId} (ho : o ∈ objs) :
    ∀ (k' : Code) {kE : Code}, eliminateDeadTupleDrop? t objs k' = some kE → kE.usesVar o = true
  | .rcDec src n kRest, kE, hE => by
    simp only [eliminateDeadTupleDrop?] at hE
    split at hE
    · cases hE
      exact usesVar_foldr_rcDec_mem kRest objs ho
    · split at hE
      · obtain ⟨k2, h2, rfl⟩ := Option.map_eq_some_iff.mp hE
        simp [Code.usesVar, elim_uses_obj ho kRest h2]
      · cases hE
  | .letLit dst ty lit k, kE, hE => by
    simp only [eliminateDeadTupleDrop?] at hE
    split at hE
    · cases hE
    · rename_i hc
      obtain ⟨k2, h2, rfl⟩ := Option.map_eq_some_iff.mp hE
      have hne : dst ≠ o := fun e => hc (by subst e; simp [ho])
      simp [Code.usesVar, hne, elim_uses_obj ho k h2]
  | .letOp dst ty op args k, kE, hE => by
    simp only [eliminateDeadTupleDrop?] at hE
    split at hE
    · cases hE
    · rename_i hc
      obtain ⟨k2, h2, rfl⟩ := Option.map_eq_some_iff.mp hE
      have hne : dst ≠ o := fun e => hc (by subst e; simp [ho])
      simp [Code.usesVar, hne, elim_uses_obj ho k h2]
  | .ret _, _, hE | .unreachable, _, hE | .jmp _ _, _, hE => by simp [eliminateDeadTupleDrop?] at hE
  | .alloc .., _, hE | .reuse .., _, hE | .rcInc .., _, hE | .call .., _, hE | .cases .., _, hE
  | .jp .., _, hE | .guard .., _, hE => by simp [eliminateDeadTupleDrop?] at hE

theorem usesVar_of_elim {t : VarId} {objs : List VarId} {x : VarId} (hx : x ≠ t) :
    ∀ (k' : Code) {kE : Code}, eliminateDeadTupleDrop? t objs k' = some kE → kE.usesVar x = false →
      k'.usesVar x = false
  | .rcDec src n kRest, kE, hE, hU => by
    simp only [eliminateDeadTupleDrop?] at hE
    split at hE
    · rename_i hc
      cases hE
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hc
      simp [Code.usesVar, Ne.symm hx, usesVar_foldr_rcDec objs hU]
    · split at hE
      · obtain ⟨k2, h2, rfl⟩ := Option.map_eq_some_iff.mp hE
        simp only [Code.usesVar, Bool.or_eq_false_iff] at hU ⊢
        exact ⟨hU.1, usesVar_of_elim hx kRest h2 hU.2⟩
      · cases hE
  | .letLit dst ty lit k, kE, hE, hU => by
    simp only [eliminateDeadTupleDrop?] at hE
    split at hE
    · cases hE
    · obtain ⟨k2, h2, rfl⟩ := Option.map_eq_some_iff.mp hE
      simp only [Code.usesVar] at hU ⊢
      split
      · rfl
      · rename_i hd; simp only [hd] at hU; exact usesVar_of_elim hx k h2 hU
  | .letOp dst ty op args k, kE, hE, hU => by
    simp only [eliminateDeadTupleDrop?] at hE
    split at hE
    · cases hE
    · obtain ⟨k2, h2, rfl⟩ := Option.map_eq_some_iff.mp hE
      simp only [Code.usesVar, Bool.or_eq_false_iff] at hU ⊢
      refine ⟨hU.1, ?_⟩
      split
      · rfl
      · rename_i hd; have := hU.2; simp only [hd] at this; exact usesVar_of_elim hx k h2 this
  | .ret _, _, hE, _ | .unreachable, _, hE, _ | .jmp _ _, _, hE, _ => by
    simp [eliminateDeadTupleDrop?] at hE
  | .alloc .., _, hE, _ | .reuse .., _, hE, _ | .rcInc .., _, hE, _ | .call .., _, hE, _
  | .cases .., _, hE, _ | .jp .., _, hE, _ | .guard .., _, hE, _ => by
    simp [eliminateDeadTupleDrop?] at hE

/-! ## Ghost allocation -/

theorem valsRel_bound {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {vs ws : List Val}, ValsRel ρ vs ws → ∀ b, Val.ptr b ∈ ws → b < N
  | [], [], _, _, hm => by simp at hm
  | v :: vs, w :: ws, h, b, hm => by
    rcases List.mem_cons.mp hm with e | hm
    · subst e
      rcases valRel_cases h.1 with ⟨a, b', rfl, e, hab⟩ | ⟨e, hnp⟩
      · cases e; exact hb a _ hab
      · exact absurd e.symm (hnp b)
    · exact valsRel_bound hb h.2 b hm
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem ghost_alloc {h h' : Heap} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hA : heapAlloc h tag objs scs = some (v, h')) (hp : CellsPos h') (hn : KeysNodup h') :
    GhostRel h.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs } h' h := by
  obtain ⟨-, hc, -⟩ := heapAlloc_cell hA
  unfold heapAlloc at hA
  split at hA
  · cases hA
  · simp only [Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨-, rfl⟩ := hA
    refine ⟨fun a ha => ?_, hc, Nat.le_succ _, hp, hn⟩
    exact lookup_writeCell_ne _ _ (Ne.symm ha)

/-! ## The `alloc` step -/

theorem allocArgs_notDead {D : List VarId} {dst : VarId} {tag : Nat} {objs : List VarId}
    {scalars : List (VarId × ScalarTy)} {k : Code}
    (hU : ∀ x ∈ D, (Code.alloc dst tag objs scalars k).usesVar x = false) :
    (∀ y ∈ objs, y ∉ D) ∧ (∀ p ∈ scalars, p.1 ∉ D) := by
  refine ⟨fun y hy hD => ?_, fun p hp hD => ?_⟩
  · have := hU y hD; simp [Code.usesVar, hy] at this
  · have := hU p.1 hD
    simp only [Code.usesVar, Bool.or_eq_false_iff, List.any_eq_false] at this
    exact this.1.2 p hp (by simp)

theorem filter_dst_usesVar {D : List VarId} {dst : VarId} {c k : Code}
    (hU : ∀ x ∈ D, c.usesVar x = false)
    (hc : ∀ x, x ≠ dst → c.usesVar x = false → k.usesVar x = false) :
    ∀ x ∈ D.filter (· != dst), k.usesVar x = false := by
  intro x hx
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
  simp only [bne_iff_ne, ne_eq] at h2
  exact hc x h2 (hU x h1)

theorem sim_alloc {n₀ : Nat} {progO : ProgEnv} (hX : ExtRename n₀ progO) {envR : VarEnv}
    {jpsR : JPEnv} {hR hR' : Heap} {dst : VarId} {tag : Nat} {objs : List VarId}
    {scalars : List (VarId × ScalarTy)} {objVals : List Val} {scPairs : List (ScalarTy × BitVec 64)}
    {v : Val} {k : Code} {Q : Val → Heap → Prop} (hm : objs.mapM envR.lookup? = some objVals)
    (hs : scalars.mapM (scRead envR) = some scPairs)
    (ha : heapAlloc hR tag objVals scPairs = some (v, hR'))
    (ih : SimGoal n₀ progO (envR.bind dst v) jpsR hR' k Q) :
    SimGoal n₀ progO envR jpsR hR (.alloc dst tag objs scalars k) Q := by
  intro u ρ D envO jpsO hO hI
  obtain ⟨H, hE, hU, hF, hJ, hNe, hNh, hNj⟩ := hI
  have hliveR : ∀ a, hR.isLive a = true → a < hR.nextAddr := fun a hl => by
    obtain ⟨b, hb⟩ := H.liveR a hl; exact (H.bound a b hb).1
  have hb : ∀ a b, ρ a = some b → b < hO.nextAddr := fun a b h => (H.bound a b h).2
  obtain ⟨rfl, hcellR, hwfR⟩ := heapAlloc_cell ha
  have hF' : UFacts (u.bindTuple dst tag objs scalars) (envR.bind dst (.ptr hR.nextAddr)) hR' :=
    ufacts_bindTuple hF hR.nextAddr (heapAlloc_keep ha hliveR) hm hs hcellR rfl rfl rfl hwfR
  -- the optimized side allocates a copy of the cell (a ghost when the tuple is eliminated)
  have hobjsND : (∀ y ∈ objs, y ∉ D) → ∃ ws, objs.mapM envO.lookup? = some ws ∧ ValsRel ρ objVals ws :=
    fun h => mapM_rel hE h hm
  have run : ∀ ws, objs.mapM envO.lookup? = some ws → ValsRel ρ objVals ws →
      (∀ x ∈ D.filter (· != dst), (unboxCode (u.bindTuple dst tag objs scalars) k).usesVar x = false) →
      ∃ ρ' w hO', heapAlloc hO tag ws scPairs = some (w, hO') ∧ AExt ρ ρ' ∧
        OmniEval progO (envO.bind dst w) jpsO hO' (unboxCode (u.bindTuple dst tag objs scalars) k)
          (Lift n₀ ρ Q) ∧ HeapRel n₀ ρ' hR' hO' := by
    intro ws hm' hws hU'
    obtain ⟨ρ', w, hO', ha', hext, hv, H'⟩ := heapAlloc_rel' H hws ha
    obtain ⟨hvn, hHn⟩ := heapAlloc_norm hNh (mapM_norm hNe hm') ha'
    refine ⟨ρ', w, hO', ha', hext, OmniEval.mono (ih _ ρ' _ _ jpsO hO' ⟨H', envRel_bind dst hv
      (envRel_mono hext (fun _ hm => hm) hE), hU', hF', ujpsRel_mono hext hJ, bind_norm hNe hvn, hHn,
      hNj⟩) (fun _ _ hq => lift_mono hext hq), H'⟩
  simp only [unboxCode] at hU ⊢
  split
  · rename_i kE hElim
    rw [hElim] at hU
    simp only at hU
    obtain ⟨ws, hm', hws⟩ := hobjsND fun y hy hD => by
      have := hU y hD; rw [elim_uses_obj hy _ hElim] at this; cases this
    obtain ⟨ρ', w, hO', ha', hext, hEv, H'⟩ := run ws hm' hws
      (filter_dst_usesVar hU fun x hx hk => usesVar_of_elim hx _ hElim hk)
    obtain ⟨rfl, -, -⟩ := heapAlloc_cell ha'
    have hEnv : EnvRel (idBelow hO.nextAddr) (dst :: D) (envO.bind dst (.ptr hO.nextAddr)) envO := by
      intro y hy
      have hyd : y ≠ dst := fun e => hy (e ▸ List.mem_cons_self)
      rw [lookup_bind]; simp only [hyd, ↓reduceIte]
      exact envRel_bound_self hb hE y (fun hm => hy (List.mem_cons_of_mem _ hm))
    have hE' := elim_sound hX dst objs (cell := { rc := 1, tag := tag, objs := ws, scalars := scPairs })
      rfl _ hElim hEv (ghost_alloc ha' H'.posO H'.nodupO) (heapRel_self H) hEnv hU
      (by rw [lookup_bind]; simp) hm' (valsRel_id_of_bound (valsRel_bound hb hws)) (ujpsRel_self hb hJ)
    exact OmniEval.mono hE' (fun _ _ hq => lift_comp (fun a b h => idBelow_of_lt (hb a b h)) hq)
  · rename_i hElim
    rw [hElim] at hU
    simp only at hU
    obtain ⟨hoND, hsND⟩ := allocArgs_notDead hU
    obtain ⟨ws, hm', hws⟩ := hobjsND hoND
    obtain ⟨ρ', w, hO', ha', hext, hEv, -⟩ := run ws hm' hws (filter_dst_usesVar hU fun x hx hk => by
      simp only [Code.usesVar, Bool.or_eq_false_iff] at hk
      have := hk.2; simp only [beq_iff_eq, Ne.symm hx, ↓reduceIte] at this; exact this)
    exact .alloc hm' (scalars_rel hE hsND hs) ha' hEv

end LeanNative.Proofs.Passes.UnboxSim
