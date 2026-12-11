import LeanNative.Proofs.Passes.PerceusUniqJP

/-!
# Heap and invariant steps for the fused Perceus simulation (`LeanNative.Proofs.Passes.PerceusUniqStep`)

Helpers for `perceus_usim` (`PerceusUniqSim`): shapes of `heapAlloc`/`heapRcDec`, the rewrite
of a fused site to `reuse`, the tracked-variable invariant `UInv` and its maintenance, and
`fused_step`, the heap simulation of `rcDec a 1; alloc` against an in-place `reuse`.
-/

namespace LeanNative.Proofs.Passes.PerceusUniq

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.PerceusFrag

/-! ## Heap operation shapes -/

theorem heapAlloc_eq {h h' : Heap} {tag : Nat} {objs : List Val} {scs : List (ScalarTy × BitVec 64)}
    {v : Val} (hA : heapAlloc h tag objs scs = some (v, h')) :
    objs.all (valWellFormed h) = true ∧ v = .ptr h.nextAddr ∧
      h' = { h.writeCell h.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs } with
        nextAddr := h.nextAddr + 1 } := by
  unfold heapAlloc at hA
  by_cases hw : objs.all (valWellFormed h) = true
  · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hA
    exact ⟨hw, hA.1.symm, hA.2.symm⟩
  · simp [hw] at hA

theorem heapRcDec_lookup {h h' : Heap} {a : Addr} (hD : heapRcDec h (.ptr a) 1 = some h') :
    ∃ o, h.lookup? a = some o := by
  unfold heapRcDec at hD
  simp only [heapRcDecAux] at hD
  cases hl : h.lookup? a with
  | none => simp [hl] at hD
  | some o => exact ⟨o, rfl⟩

theorem heapRcDec_unique_dead {h h' : Heap} {a : Addr} {o : HeapObj} (hl : h.lookup? a = some o)
    (hrc : o.rc = 1) (hD : heapRcDec h (.ptr a) 1 = some h') : h'.lookup? a = none := by
  unfold heapRcDec at hD
  have hlt := HeapRename.eraseCell_length_lt hl
  obtain ⟨f, hf⟩ : ∃ f, h.cells.length = f + 1 := ⟨h.cells.length - 1, by omega⟩
  rw [hf] at hD
  simp only [heapRcDecAux, hl, Option.bind_eq_bind, Option.bind_some, hrc, Nat.lt_irrefl,
    ↓reduceIte] at hD
  exact dead_of_objsSub (heapRcDecList_objsSub_of f (heapRcDecAux_objsSub f) hD)
    (lookup_eraseCell_self h a)

theorem perceusCode_fused {ov : List VarId} {slot dst : VarId} {n tag : Nat} {objs : List VarId}
    {scs : List (VarId × ScalarTy)} {k0 : Code}
    (hf : fuses ov slot n (perceusCode ov (.alloc dst tag objs scs k0)) = true) :
    perceusCode ov (.rcDec slot n (.alloc dst tag objs scs k0)) =
      .reuse dst slot tag objs scs (perceusCode (setVarType ov dst .obj) k0) := by
  simp only [perceusCode, fuses, Bool.and_eq_true, beq_iff_eq] at hf ⊢
  obtain ⟨⟨rfl, h2⟩, h3⟩ := hf
  simp only [List.contains_iff_mem, Bool.not_eq_true'] at h2 h3
  simp_all

/-! ## The tracked-variable invariant -/

def UInv (n₀ : Nat) (ρ₀ ρ : AMap) (D U : List VarId) (envR envO : VarEnv) (jpsR jpsO : JPEnv)
    (hR : Heap) : Prop :=
  ∀ x ∈ U, ∃ a, envR.lookup? x = some (.ptr a) ∧ x ∉ D ∧ n₀ ≤ a ∧ ρ₀ a = none ∧
    EnvRel (eraseA ρ a) (x :: D) envR envO ∧ UJpsRel (eraseA ρ a) jpsR jpsO ∧ CellAvoid hR a

theorem uinv_nil (n₀ : Nat) (ρ₀ ρ : AMap) (D : List VarId) (envR envO : VarEnv) (jpsR jpsO : JPEnv)
    (hR : Heap) : UInv n₀ ρ₀ ρ D [] envR envO jpsR jpsO hR := fun _ hm => absurd hm List.not_mem_nil

theorem uinv_heap {n₀ : Nat} {ρ₀ ρ : AMap} {D U : List VarId} {envR envO : VarEnv} {jpsR jpsO : JPEnv}
    {hR hR' : Heap} (hI : UInv n₀ ρ₀ ρ D U envR envO jpsR jpsO hR) (hS : ObjsSub hR hR')
    {U' : List VarId} (hU : ∀ x ∈ U', x ∈ U) {envO' : VarEnv}
    (hE : ∀ a x, EnvRel (eraseA ρ a) (x :: D) envR envO → EnvRel (eraseA ρ a) (x :: D) envR envO') :
    UInv n₀ ρ₀ ρ D U' envR envO' jpsR jpsO hR' := by
  intro x hx
  obtain ⟨a, h1, h2, h3, h4, h5, h6, h7⟩ := hI x (hU x hx)
  exact ⟨a, h1, h2, h3, h4, hE a x h5, h6, cellAvoid_of_objsSub h7 hS⟩

/-- Binding `dst` to related values that avoid every tracked address. -/
theorem uinv_bind {n₀ : Nat} {ρ₀ ρ : AMap} {D U : List VarId} {envR envO : VarEnv} {jpsR jpsO : JPEnv}
    {hR : Heap} (hI : UInv n₀ ρ₀ ρ D U envR envO jpsR jpsO hR) (dst : VarId) {v w : Val}
    {U' : List VarId} (hU : ∀ x ∈ U', x ∈ U ∧ x ≠ dst)
    (hv : ∀ x ∈ U', ∀ a, envR.lookup? x = some (.ptr a) → ValRel (eraseA ρ a) v w) :
    UInv n₀ ρ₀ ρ (D.filter (· != dst)) U' (envR.bind dst v) (envO.bind dst w) jpsR jpsO hR := by
  intro x hx
  obtain ⟨hxU, hxd⟩ := hU x hx
  obtain ⟨a, h1, h2, h3, h4, h5, h6, h7⟩ := hI x hxU
  refine ⟨a, ?_, fun hm => h2 (List.mem_filter.mp hm).1, h3, h4, ?_, h6, h7⟩
  · rw [AiPccJoinProofs.lookup_bind]; simp only [hxd, ↓reduceIte]; exact h1
  · refine envRel_mono (aext_refl _) (fun y hy => ?_) (envRel_bind dst (hv x hx a h1) h5)
    obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
    rcases List.mem_cons.mp hy1 with rfl | hy1
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hy1, hy2⟩)

theorem drop_sub {U : List VarId} {p : VarId → Bool} {x : VarId} (hx : x ∈ drop U p) :
    x ∈ U ∧ p x = false := by
  simp only [drop, List.mem_filter, Bool.not_eq_true'] at hx; exact hx

theorem rho_next_none {n₀ : Nat} {ρ : AMap} {hR hO : Heap} (H : HeapRel n₀ ρ hR hO) :
    ρ hR.nextAddr = none := by
  cases hc : ρ hR.nextAddr with
  | none => rfl
  | some b' => exact absurd (H.bound _ _ hc).1 (Nat.lt_irrefl _)

/-! ## The fused heap step -/

/-- The reference frees the unique cell `a` (`rcDec … 1`) and allocates; the optimized program
    reuses `b = ρ a` in place. The result is related by a map that agrees with `eraseA ρ a` away
    from the new address. -/
theorem fused_step {n₀ : Nat} {ρ : AMap} {hR0 hR hO : Heap} (H : HeapRel n₀ ρ hR0 hO) {a b : Addr}
    (hab : ρ a = some b) (hna : n₀ ≤ a) (hCA : CellAvoid hR0 a)
    (hD : heapRcDec hR0 (.ptr a) 1 = some hR) {tag : Nat} {objs objs' : List Val}
    {scs : List (ScalarTy × BitVec 64)} (hobjs : ValsRel (eraseA ρ a) objs objs') {v : Val}
    {hR' : Heap} (hA : heapAlloc hR tag objs scs = some (v, hR')) :
    ∃ ρ' w hO', heapReuse hO (.ptr b) tag objs' scs = some (w, hO') ∧ ValRel ρ' v w ∧
      HeapRel n₀ ρ' hR' hO' ∧ AExt (eraseA ρ a) (eraseA ρ' hR.nextAddr) ∧
      v = .ptr hR.nextAddr ∧ ρ hR.nextAddr = none ∧ n₀ ≤ hR.nextAddr ∧
      CellAvoid hR' hR.nextAddr := by
  obtain ⟨hO1, hd', HD⟩ := heapRcDec_rel H (v := .ptr a) (w := .ptr b) ⟨b, hab, rfl⟩ hD
  have hobjs' : ValsRel ρ objs objs' := valsRel_mono (aext_eraseA ρ a) hobjs
  obtain ⟨hwf, rfl, rfl⟩ := heapAlloc_eq hA
  have hnR := rho_next_none HD
  have hCA' := cellAvoid_alloc_fresh HD (tag := tag) (scs := scs) hobjs'
  -- the generic (non-fused) outcome: a fresh allocation in the dropped heap
  have halloc : ∃ ρ' w hO', heapAlloc hO1 tag objs' scs = some (w, hO') ∧
      ValRel ρ' (.ptr hR.nextAddr) w ∧
      HeapRel n₀ ρ' { hR.writeCell hR.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs }
        with nextAddr := hR.nextAddr + 1 } hO' ∧
      AExt (eraseA ρ a) (eraseA ρ' hR.nextAddr) := by
    obtain ⟨w, hO', ha', -, hv, H'⟩ := heapAlloc_rel HD hobjs' hA
    refine ⟨_, w, hO', ha', hv, H', fun c d hc => ?_⟩
    simp only [eraseA, allocMap] at hc ⊢
    by_cases e1 : c = a
    · simp [e1] at hc
    · simp only [e1, ↓reduceIte] at hc
      have e2 : c ≠ hR.nextAddr := fun e => by rw [e, hnR] at hc; cases hc
      simp [e2, hc]
  obtain ⟨ρa, wa, hOa, ha1, ha2, ha3, ha4⟩ := halloc
  obtain ⟨o, hl⟩ := heapRcDec_lookup hD
  obtain ⟨o', ho', hrel⟩ := lookup_rel H hab hl
  have hfresh : (∃ ρ' w hO', heapReuse hO (.ptr b) tag objs' scs = some (w, hO') ∧
      ValRel ρ' (.ptr hR.nextAddr) w ∧
      HeapRel n₀ ρ' { hR.writeCell hR.nextAddr { rc := 1, tag := tag, objs := objs, scalars := scs }
          with nextAddr := hR.nextAddr + 1 } hO' ∧
      AExt (eraseA ρ a) (eraseA ρ' hR.nextAddr)) := by
    simp only [heapReuse, ho', Option.bind_eq_bind, Option.bind_some]
    by_cases h1 : o'.rc = 1
    · have hrc : o.rc = 1 := hrel.1 ▸ h1
      rw [heapRcDec_unique_drop ho' h1 hd']
      simp only [h1, beq_self_eq_true, ↓reduceIte, Option.bind_some, all_wf_rel HD hobjs', hwf,
        Bool.not_true, Bool.false_eq_true]
      split
      · refine ⟨fuseMap ρ a hR.nextAddr b, _, _, rfl, ⟨b, by simp [fuseMap], rfl⟩,
          fuse_heapRel HD hab hna (heapRcDec_unique_dead hl hrc hD)
            (cellAvoid_of_objsSub hCA (heapRcDec_objsSub hD)) hobjs'
            (fun c hc e => ptr_not_mem_of_valsRel_eraseA hobjs (e ▸ hc)), ?_⟩
        rw [eraseA_fuseMap hnR]; exact aext_refl _
      · exact ⟨ρa, wa, hOa, ha1, ha2, ha3, ha4⟩
    · have h1' : (o'.rc == 1) = false := by simpa using h1
      simp only [h1', Bool.false_eq_true, ↓reduceIte, hd', Option.bind_some]
      exact ⟨ρa, wa, hOa, ha1, ha2, ha3, ha4⟩
  obtain ⟨ρ', w, hO', h1, h2, h3, h4⟩ := hfresh
  exact ⟨ρ', w, hO', h1, h2, h3, h4, rfl, hnR, HD.n0R, hCA'⟩

/-! ## Transport lemmas for the simulation -/

theorem lift_orLift {n₀ N : Nat} {ρ₀ : AMap} (hb : ∀ a b, ρ₀ a = some b → b < N)
    {Q : Val → Heap → Prop} {w : Val} {h : Heap}
    (hL : Lift n₀ (idBelow N) (OrLift n₀ N (Lift n₀ ρ₀ Q)) w h) : Lift n₀ ρ₀ Q w h := by
  obtain ⟨σ, hσ, v, h1, hq, hv, H⟩ := hL
  have hfix : ∀ a b, ρ₀ a = some b → idBelow N b = some b := fun a b e => idBelow_of_lt (hb a b e)
  rcases hq with hq | hq
  · exact lift_comp hfix ⟨σ, hσ, v, h1, hq, hv, H⟩
  · exact lift_comp hfix (lift_comp (fun a b e => by
      obtain ⟨rfl, hlt⟩ := idBelow_some e; exact idBelow_of_lt hlt) ⟨σ, hσ, v, h1, hq, hv, H⟩)

theorem envRel_clean' {ρ : AMap} {D D' : List VarId} {envR envO : VarEnv} (hE : EnvRel ρ D' envR envO)
    (hD : ∀ y ∈ D, y ∈ D') : EnvRel ρ D' envR (cleanEnv D envO) := by
  intro y hy
  rw [lookup_cleanEnv]
  have : y ∉ D := fun hm => hy (hD y hm)
  simp only [this, ↓reduceIte]
  exact hE y hy

theorem aext_eraseA_alloc {ρ : AMap} {N N' : Addr} (hnR : ρ N = none) :
    AExt ρ (eraseA (allocMap ρ N N') N) := fun c d hc => by
  have e : c ≠ N := fun e => by rw [e, hnR] at hc; cases hc
  simp [eraseA, allocMap, e, hc]

theorem aext_eraseA_alloc' {ρ : AMap} {N N' a : Addr} (hnR : ρ N = none) :
    AExt (eraseA ρ a) (eraseA (allocMap ρ N N') a) := fun c d hc => by
  simp only [eraseA] at hc ⊢
  by_cases e1 : c = a
  · simp [e1] at hc
  · simp only [e1, ↓reduceIte] at hc ⊢
    have e : c ≠ N := fun e => by rw [e, hnR] at hc; cases hc
    simp [allocMap, e, hc]

theorem uses_filter {D : List VarId} {c k : Code} {dst : VarId}
    (hU : ∀ x ∈ D, c.usesVar x = false) (hk : ∀ x, c.usesVar x = false → x ≠ dst → k.usesVar x = false) :
    ∀ x ∈ D.filter (· != dst), k.usesVar x = false := fun x hx => by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
  exact hk x (hU x h1) (by simpa using h2)

end LeanNative.Proofs.Passes.PerceusUniq
