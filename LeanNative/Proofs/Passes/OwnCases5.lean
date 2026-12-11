import LeanNative.Proofs.Passes.OwnCases4

/-!
# The `rcDec` case of `perceus_osim` (`LeanNative.Proofs.Passes.OwnCases5`)

A Perceus fusion site `rcDec slot 1; k` is rewritten when the *optimized* continuation is an
`alloc`. Zero-count elision and borrow cancellation can make it one even when `k` is not
(e.g. `k = rcInc x 0 (alloc …)`), so the simulation assumes `decOK`: after every `rcDec _ 1`, the
continuation is not headed by a zero-count `rcInc`/`rcDec` and not by an `rcInc` whose
continuation is an `rcInc`/`rcDec` (`decHead`). Under it the optimized continuation is an `alloc`
exactly when `k` is (`perceusCode_alloc_of_decHead`).
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.PerceusFrag
open LeanNative.Proofs.Passes.PerceusUniq

theorem cancel_head {x : VarId} {n : Nat} : ∀ {c r : Code}, cancelReadOnlyBorrow? x n c = some r →
    (∃ s m k, c = .rcDec s m k) ∨ (∃ d t l k, r = .letLit d t l k) ∨ (∃ d t o a k, r = .letOp d t o a k)
  | .rcDec _ _ _, _, _ => .inl ⟨_, _, _, rfl⟩
  | .letLit d t l k, r, h => by
    simp only [cancelReadOnlyBorrow?] at h
    split at h
    · cases h
    · obtain ⟨k', -, rfl⟩ := Option.map_eq_some_iff.1 h; exact .inr (.inl ⟨_, _, _, _, rfl⟩)
  | .letOp d t o a k, r, h => by
    simp only [cancelReadOnlyBorrow?] at h
    split at h
    · cases h
    · obtain ⟨k', -, rfl⟩ := Option.map_eq_some_iff.1 h; exact .inr (.inr ⟨_, _, _, _, _, rfl⟩)
  | .alloc _ _ _ _ _, _, h | .reuse _ _ _ _ _ _, _, h | .rcInc _ _ _, _, h | .call _ _ _ _ _, _, h
  | .cases _ _ _, _, h | .jp _ _ _ _, _, h | .jmp _ _, _, h | .guard _ _ _, _, h | .ret _, _, h
  | .unreachable, _, h => by simp [cancelReadOnlyBorrow?] at h

theorem perceusCode_not_rc {ov : List VarId} {k : Code} (h1 : ∀ s m k', k ≠ .rcInc s m k')
    (h2 : ∀ s m k', k ≠ .rcDec s m k') :
    (∀ s m k', perceusCode ov k ≠ .rcInc s m k') ∧ (∀ s m k', perceusCode ov k ≠ .rcDec s m k') := by
  cases k with
  | rcInc s m k' => exact absurd rfl (h1 s m k')
  | rcDec s m k' => exact absurd rfl (h2 s m k')
  | cases sc alts d => constructor <;> intros <;> simp [perceusCode]
  | _ => constructor <;> intros <;> simp [perceusCode]

theorem perceusCode_alloc_of_decHead {ov : List VarId} {k : Code} (hk : decHead k = true)
    {dst : VarId} {tag : Nat} {objs : List VarId} {scs : List (VarId × ScalarTy)} {r : Code}
    (h : perceusCode ov k = .alloc dst tag objs scs r) :
    ∃ k0, k = .alloc dst tag objs scs k0 ∧ r = perceusCode (setVarType ov dst .obj) k0 := by
  cases k with
  | alloc d t o s k0 =>
    simp only [perceusCode, Code.alloc.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨k0, rfl, rfl⟩
  | rcInc src n k1 =>
    have hn : n ≠ 0 := by rintro rfl; simp [decHead] at hk
    have h1 : ∀ s m k', k1 ≠ .rcInc s m k' := by rintro s m k' rfl; cases n <;> simp_all [decHead]
    have h2 : ∀ s m k', k1 ≠ .rcDec s m k' := by rintro s m k' rfl; cases n <;> simp_all [decHead]
    obtain ⟨p1, p2⟩ := perceusCode_not_rc (ov := ov) h1 h2
    rw [perceusCode_rcInc] at h
    have hn' : (n == 0) = false := by simpa using hn
    simp only [hn', Bool.false_eq_true, ↓reduceIte] at h
    unfold incOut cancelOr at h
    split at h
    · rename_i s m k2 e; exact absurd e (p1 s m k2)
    · split at h
      · rename_i kb hc
        rcases cancel_head hc with ⟨s, m, k', e⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
        · exact absurd e (p2 s m k')
        · cases h
        · cases h
      · cases h
  | rcDec src n k1 =>
    have hn : n ≠ 0 := by rintro rfl; simp [decHead] at hk
    have hn' : (n == 0) = false := by simpa using hn
    simp only [perceusCode, hn', Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · split at h <;> cases h
    · cases h
  | cases sc alts d => simp [perceusCode] at h
  | _ => simp [perceusCode] at h

/-! ## The static step of `rcDec` -/

theorem heapShaped_sub {h h' : Heap} (hS : HeapShaped h) (hO : ObjsSub h h') : HeapShaped h' := by
  intro c o' hl u hu
  obtain ⟨o, ho, he⟩ := hO c o' hl
  exact hS c o ho u (he ▸ hu)

/-- What an `rcDec` does to the frame. -/
theorem take_step {S S' : OSt} {R : List Val} {env : VarEnv} {h h' : Heap} {src : VarId} {n : Nat}
    {v : Val} (hF : FInv S R env h) (hT : take S src n = some S') (hl : env.lookup? src = some v)
    (hD : heapRcDec h v n = some h') :
    FInv S' R env h' ∧ Pres R h h' ∧ S'.1 = S.1 ∧ S'.2.2 = S.2.2 ∧ TokLe S'.2.1 S.2.1 ∧
      RcInv h (List.replicate n v ++ (R ++ FT S'.2.1 env)) := by
  obtain ⟨hW, hN, hC, hU, hI, hSh, hK⟩ := hF
  obtain ⟨c, hc, e1, e2, hW', hle, -, hpc⟩ := take_spec hW hK hT
  have hcv : cv env c = v := Option.some.inj ((lookup_cv ⟨hW, hN, hC, hU, hI, hSh, hK⟩ hc).symm.trans hl)
  rw [hcv] at hpc
  have hI0 : RcInv h (List.replicate n v ++ (R ++ FT S'.2.1 env)) :=
    rcInv_sub hI (fun a => by have := hpc a; simp only [pc_append] at this ⊢; omega)
  have hPa := heapRcDec_pres hI0 hD
  refine ⟨⟨hW', e1 ▸ hN, fun x c hx => hC x c (e1 ▸ hx), fun x hx => hU x (e1 ▸ hx),
    heapRcDec_rcInv hI0 hD, heapShaped_sub hSh (heapRcDec_objsSub hD),
    kindL_transport (kindL_tokLe hle hK) hPa (fun _ he => he) (kindL_tokLe hle hK)⟩,
    fun c hc => hPa c (reach_mono (fun a h1 => by rw [pc_append]; omega) hc), e1, e2, hle, hI0⟩

theorem varU_tokLe {S S' : OSt} (e1 : S'.1 = S.1) (hle : TokLe S'.2.1 S.2.1) (x : VarId)
    (hu : varU S' x = true) : varU S x = true := by
  unfold varU at hu ⊢; rw [e1] at hu
  split at hu
  · exact usableL_mono hle hu
  · cases hu

/-- The frame after a `take`, related at a new renaming `ρ'` that agrees with `ρ` on the
    usable variables. -/
theorem take_rel {sig : Sig} {rt : Bool} {S S' : OSt} {env envO : VarEnv} {ρ ρ' : AMap}
    {jps jpsO : List JPEntry} (e1 : S'.1 = S.1) (e2 : S'.2.2 = S.2.2) (hle : TokLe S'.2.1 S.2.1)
    (hρ : ∀ x v w, varU S' x = true → env.lookup? x = some v → ValRel ρ v w → ValRel ρ' v w)
    (hUb : ∀ x, lk S.1 x = none → env.lookup? x = none)
    (hE : EnvRel ρ (deadOf S) env envO) (hJ : OJpsRel sig rt ρ S env S S.2.2 jps jpsO) :
    EnvRel ρ' (deadOf S') env envO ∧ OJpsRel sig rt ρ' S' env S' S'.2.2 jps jpsO := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have hx0 : x ∉ deadOf S := fun h => hx (dead_tokLe e1 hle x h)
    have := hE x hx0
    cases hl : env.lookup? x with
    | none => rw [hl] at this; revert this; cases envO.lookup? x <;> exact id
    | some v =>
      rw [hl] at this
      cases hlo : envO.lookup? x with
      | none => rw [hlo] at this; exact this
      | some w =>
        rw [hlo] at this
        show ValRel ρ' v w
        by_cases hb : lk S'.1 x = none
        · rw [e1] at hb; rw [hUb x hb] at hl; cases hl
        · exact hρ x v w (varU_of_not_dead hx hb) hl this
  · rw [e2]
    exact ojps_transfer (older_tokLe e1 hle) (fun _ _ => rfl) (fun x _ hu => varU_tokLe e1 hle x hu)
      (fun x v w _ hu hl hv => hρ x v w hu hl hv) hJ

theorem osim_rcDec {progO : ProgEnv} {sig : Sig} {rt : Bool} {env : VarEnv} {jps : JPEnv} {h h' : Heap}
    {src : VarId} {v : Val} {n : Nat} {k : Code} {Q : Val → Heap → Prop}
    (hl : env.lookup? src = some v) (hD : heapRcDec h v n = some h')
    (ih : OMotive progO sig rt env jps h' k Q)
    (ihF : ∀ dst tag objs scs k0, k = .alloc dst tag objs scs k0 →
      OFused progO sig rt env jps h' dst tag objs scs k0 Q)
    (hdh : n = 1 → decHead k = true) :
    OMotive progO sig rt env jps h (.rcDec src n k) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr hd H hE hIR hJR hJ hS
  simp only [okCode, Bool.and_eq_true] at hS
  obtain ⟨hu, hS⟩ := hS
  split at hS
  · rename_i S' hT
    by_cases hfu : fuses ov src n (perceusCode ov k) = true
    · obtain ⟨dst, tag, objs, scs, r, hk'⟩ : ∃ dst tag objs scs r,
          perceusCode ov k = .alloc dst tag objs scs r := by
        revert hfu; cases perceusCode ov k <;> simp [fuses]
      have hfu0 := hfu
      rw [hk'] at hfu0
      simp only [fuses, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
        at hfu0
      obtain ⟨⟨rfl, -⟩, hso⟩ := hfu0
      obtain ⟨k0, rfl, rfl⟩ := perceusCode_alloc_of_decHead (hdh rfl) hk'
      rw [perceusCode_fused hfu]
      exact ihF _ _ _ _ _ rfl hF hP h0 hr hd H hE hIR hJR hJ hu hT hl hD (by simpa using hso) hS
    · have hnf : noFuseSite ov src n (perceusCode ov k) = true := by simp [noFuseSite, hfu]
      rw [perceusCode_rcDec_noFuse hnf]
      obtain ⟨hF', hPR, e1, e2, hle, -⟩ := take_step hF hT hl hD
      obtain ⟨hE', hJ'⟩ := take_rel e1 e2 hle (fun _ _ _ _ _ h => h) hF.2.2.2.1 hE hJ
      have hP' := pres_trans hP hPR (fun _ h => h)
      have hd' : ∀ a b, ρ₀ a = some b → Reach R h' a := fun a b e =>
        reach_transport hPR (fun _ h => h) (hd a b e)
      by_cases hn : n = 0
      · subst hn
        obtain rfl := PerceusRC.heapRcDec_zero hD
        simp only [beq_self_eq_true, ↓reduceIte]
        exact ih hF' hP' h0 hr hd' H hE' hIR hJR hJ' hS
      · have hn' : (n == 0) = false := by simpa using hn
        simp only [hn', Bool.false_eq_true, ↓reduceIte]
        obtain ⟨w, hl', hv⟩ := envRel_lookup hE (not_dead_of_usable hu) hl
        obtain ⟨hO', hD', H'⟩ := heapRcDec_rel H hv hD
        exact .rcDec hl' hD' (ih hF' hP' h0 hr hd' H' hE' hIR hJR hJ' hS)
  · cases hS

end LeanNative.Proofs.Passes.Own
