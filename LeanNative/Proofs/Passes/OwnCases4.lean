import LeanNative.Proofs.Passes.OwnCases3
import LeanNative.Proofs.Passes.PerceusCancel

/-!
# The `rcInc` case of `perceus_osim` (`LeanNative.Proofs.Passes.OwnCases4`)

The reference increments and gains tokens; the optimized code runs `incOut` (zero-count elision,
merging, borrow cancellation), whose result is related back with `incOut_eval` and composed with
the frame's renaming (`liftO_orLift`).
-/

namespace LeanNative.Proofs.Passes.Own

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Transform.PerceusReuse
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.PerceusSim
open LeanNative.Proofs.Passes.AiPccJoinProofs (lookup_bind)

/-! ## Increments on the reference heap -/

theorem heapRcInc_cases {h h' : Heap} {v : Val} {n : Nat} (hi : heapRcInc h v n = some h') :
    (h' = h ∧ (n = 0 ∨ ∀ a, v ≠ .ptr a)) ∨
      ∃ a o, v = .ptr a ∧ h.lookup? a = some o ∧ h' = h.writeCell a { o with rc := o.rc + n } := by
  unfold heapRcInc at hi
  split at hi
  · rename_i hn
    split at hi
    · cases hi; exact .inl ⟨rfl, .inl (by simpa using hn)⟩
    · cases hi
  · split at hi
    · cases hi; exact .inl ⟨rfl, .inr (fun _ e => by cases e)⟩
    · cases hi; exact .inl ⟨rfl, .inr (fun _ e => by cases e)⟩
    · cases hi; exact .inl ⟨rfl, .inr (fun _ e => by cases e)⟩
    · rename_i a
      split at hi
      · cases hi
      · rename_i o ho
        cases hi; exact .inr ⟨a, o, rfl, ho, rfl⟩

theorem rcInv_inc {h h' : Heap} {v : Val} {n : Nat} {T : List Val} (hI : RcInv h T)
    (hi : heapRcInc h v n = some h') : RcInv h' (List.replicate n v ++ T) := by
  rcases heapRcInc_cases hi with ⟨rfl, hn⟩ | ⟨a, o, rfl, ho, rfl⟩
  · refine rcInv_sub hI (fun c => ?_)
    rw [pc_append]
    rcases hn with rfl | hn
    · simp [pc]
    · rw [pc_nonptr hn c n]; omega
  · have hpos := HeapRename.lookup_rc_pos ho
    refine ⟨cellsPos_writeCell hI.1 a (by simp; omega), keysNodup_writeCell hI.2.1 a _, fun c => ?_⟩
    rw [refs_write (o' := { o with rc := o.rc + n }) hI.2.1 ho rfl c, pc_append, pc_replicate]
    have hc := hI.2.2 c
    by_cases e : a = c
    · subst e
      rw [rcOf_write_self _ _ (by simp; omega), ← rcOf_lookup ho]
      simp only [↓reduceIte]; omega
    · rw [rcOf_write_ne _ _ e]
      have : (Val.ptr a = Val.ptr c) = False := by simp [e]
      simp only [this, ↓reduceIte]; omega

theorem inc_sameCell {h h' : Heap} {v : Val} {n : Nat} (hi : heapRcInc h v n = some h') {c : Addr}
    {o : HeapObj} (hc : h.lookup? c = some o) : SameCell h h' c := by
  rcases heapRcInc_cases hi with ⟨rfl, -⟩ | ⟨a, o', rfl, ho, rfl⟩
  · exact ⟨o, o, hc, hc, rfl, rfl, rfl⟩
  · by_cases e : a = c
    · subst e; rw [ho] at hc; cases hc
      exact ⟨o, _, ho, HeapRename.lookup_writeCell_self _ _ _ (by simp; have := HeapRename.lookup_rc_pos ho; omega),
        rfl, rfl, rfl⟩
    · exact ⟨o, o, hc, by rw [HeapRename.lookup_writeCell_ne _ _ e]; exact hc, rfl, rfl, rfl⟩

theorem pres_inc {h h' : Heap} {v : Val} {n : Nat} {T : List Val} (hI : RcInv h T)
    (hi : heapRcInc h v n = some h') : Pres T h h' := fun _ hc =>
  let ⟨_, ho⟩ := reach_live hI hc; inc_sameCell hi ho

theorem heapShaped_inc {h h' : Heap} {v : Val} {n : Nat} (hS : HeapShaped h)
    (hi : heapRcInc h v n = some h') : HeapShaped h' := by
  intro c o hl u hu
  rcases heapRcInc_cases hi with ⟨rfl, -⟩ | ⟨a, o', rfl, ho, rfl⟩
  · exact hS c o hl u hu
  · by_cases e : a = c
    · subst e
      rw [HeapRename.lookup_writeCell_self _ _ _ (by simp; have := HeapRename.lookup_rc_pos ho; omega)] at hl
      cases hl; exact hS a o' ho u hu
    · rw [HeapRename.lookup_writeCell_ne _ _ e] at hl; exact hS c o hl u hu

/-! ## The static step of `rcInc` -/

theorem dead_mono {S S1 : OSt} (e1 : S1.1 = S.1) (hU : ∀ x, varU S1 x = true → varU S x = true)
    (x : VarId) (hx : x ∈ deadOf S) : x ∈ deadOf S1 := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨he1, he2⟩ := List.mem_filter.mp he
  refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨e1 ▸ he1, ?_⟩, rfl⟩
  cases hu : varU S1 e.1
  · rfl
  · rw [hU _ hu] at he2; cases he2

/-- What an `rcInc` does to the frame. -/
theorem give_step {S S' : OSt} {R : List Val} {env : VarEnv} {h h' : Heap} {src : VarId} {n : Nat}
    {v : Val} (hF : FInv S R env h) (hg : give S src n = some S') (hu : varU S src = true)
    (hl : env.lookup? src = some v) (hi : heapRcInc h v n = some h') :
    FInv S' R env h' ∧ S'.1 = S.1 ∧ S'.2.2 = S.2.2 ∧ Older S S' ∧
      (∀ x, varU S' x = true → varU S x = true) ∧ Pres R h h' := by
  obtain ⟨hW, hN, hC, hU, hI, hSh, hK⟩ := hF
  have hIR : RcInv h R := rcInv_sub hI (fun a => by rw [pc_append]; omega)
  have hPR := pres_inc hIR hi
  obtain ⟨c, t, k, p, hc, hlc, hcase⟩ := give_eq hg
  have hcv : cv env c = v := Option.some.inj ((lookup_cv ⟨hW, hN, hC, hU, hI, hSh, hK⟩ hc).symm.trans hl)
  rcases hcase with ⟨hk, rfl⟩ | ⟨hk1, hk4, rfl⟩
  · have hn : ∀ a, v ≠ .ptr a := hcv ▸ (kone_of_lk hK hlc).1 hk
    have hh : h' = h := by
      rcases heapRcInc_cases hi with ⟨e, -⟩ | ⟨a, _, e, -, -⟩
      · exact e
      · exact absurd e (hn a)
    subst hh
    exact ⟨⟨hW, hN, hC, hU, hI, hSh, hK⟩, rfl, rfl, older_refl _, fun _ h => h, hPR⟩
  · have hcu : usableL S.2.1 c = true := by unfold varU at hu; rw [hc] at hu; exact hu
    have hW' := swf_setTok hW c (t + n)
    refine ⟨⟨hW', hN, hC, hU, ?_, heapShaped_inc hSh hi,
      kindL_setTok_up hW.1 hcu (kindL_transport hK (pres_inc hI hi) (fun _ h => h) hK)⟩,
      rfl, rfl, ⟨⟨[], rfl⟩, [], _, rfl, shp_symm (shp_setTok _ _ _)⟩, fun x hx => ?_, hPR⟩
    · refine rcInv_sub (rcInv_inc hI hi) (fun a => ?_)
      have := pc_FT_setTok (env := env) a hW.1 hlc (t + n)
      simp only [pc_append, pc_replicate, hcv] at this ⊢
      by_cases hva : v = .ptr a <;> simp only [hva, ↓reduceIte] at this ⊢ <;> omega
    · unfold varU at hx ⊢
      split at hx
      · rename_i c' hc'
        rw [show lk S.1 x = some c' from hc']; exact usable_setTok_up hW.1 hcu hx
      · cases hx

/-! ## The optimized side: borrow cancellation, related back -/

theorem envRel_self_of_inRange {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) {env : VarEnv}
    (hR : InRange ρ env) : EnvRel (idBelow N) [] env env := by
  intro x _
  cases hx : env.lookup? x with
  | none => trivial
  | some w =>
    show ValRel (idBelow N) w w
    cases w with
    | ptr b => obtain ⟨a, ha⟩ := hR x b hx; exact ⟨b, idBelow_of_lt (hb a b ha), rfl⟩
    | word _ _ => rfl
    | imm _ => rfl
    | unit => rfl

mutual
theorem rjp_self_of_jInR {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {e : JPEntry}, JInR ρ e → RJPRel (idBelow N) e e
  | .mk _ _ _ _ _, ⟨h1, h2⟩ =>
    ⟨rfl, rfl, rfl, rjps_self_of_jsInR hb h2, [], envRel_self_of_inRange hb h1, fun _ hx => by cases hx⟩

theorem rjps_self_of_jsInR {ρ : AMap} {N : Nat} (hb : ∀ a b, ρ a = some b → b < N) :
    ∀ {l : List JPEntry}, JsInR ρ l → RJpsRel (idBelow N) l l
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨rjp_self_of_jInR hb h1, rjps_self_of_jsInR hb h2⟩
end

theorem liftO_orLift {N : Nat} {ρ₀ ρr : AMap} (hb0 : ∀ a b, ρ₀ a = some b → b < N)
    (hbr : ∀ a b, ρr a = some b → b < N) {Q : Val → Heap → Prop} {w : Val} {h : Heap}
    (hL : OrLift 0 N (LiftO ρ₀ ρr Q) w h) : LiftO ρ₀ ρr Q w h := by
  rcases hL with hL | ⟨σ, hσ, v', h1, ⟨ρ', hρ, hrs, u, hR, hq, hu, H1⟩, hv', H2⟩
  · exact hL
  · refine ⟨amapComp σ ρ', fun a b hab => amapComp_of (hρ a b hab) (hσ b b (idBelow_of_lt (hb0 a b hab))),
      fun a b hab => ?_, u, hR, hq, valRel_comp hu hv', heapRel_comp H1 H2⟩
    obtain ⟨a', ha'⟩ := hrs a b hab
    exact ⟨a', amapComp_of ha' (hσ b b (idBelow_of_lt (hbr a b hab)))⟩

theorem osim_rcInc {progO : ProgEnv} (hX : ExtRename 0 progO) {sig : Sig} {rt : Bool} {env : VarEnv}
    {jps : JPEnv} {h h' : Heap} {src : VarId} {v : Val} {n : Nat} {k : Code} {Q : Val → Heap → Prop}
    (hl : env.lookup? src = some v) (hi : heapRcInc h v n = some h')
    (ih : OMotive progO sig rt env jps h' k Q) : OMotive progO sig rt env jps h (.rcInc src n k) Q := by
  intro S R h₀ ρ₀ ρr ρ hO envO jpsO ov hF hP h0 hr hd H hE hIR hJR hJ hS
  simp only [okCode, Bool.and_eq_true] at hS
  obtain ⟨hu, hS⟩ := hS
  split at hS
  · rename_i S' hg
    obtain ⟨hF', e1, e2, hold, hU', hPR⟩ := give_step hF hg hu hl hi
    obtain ⟨w, hl', hv⟩ := envRel_lookup hE (not_dead_of_usable hu) hl
    obtain ⟨hO', hi', H'⟩ := heapRcInc_rel H hv hi
    have hE' : EnvRel ρ (deadOf S') env envO := envRel_mono (aext_refl ρ) (dead_mono e1 hU') hE
    have hJ' : OJpsRel sig rt ρ S' env S' S'.2.2 jps jpsO := by
      rw [e2]
      exact ojps_transfer hold (fun _ _ => rfl) (fun x _ hx => hU' x hx) (fun _ _ _ _ _ _ h => h) hJ
    have hin := ih (ov := ov) hF' (pres_trans hP hPR (fun _ h => h)) h0 hr
      (fun a b e => reach_transport hPR (fun _ h => h) (hd a b e)) H' hE' hIR hJR hJ' hS
    rw [perceusCode_rcInc]
    by_cases hn : n = 0
    · subst hn
      obtain rfl : hO' = hO := by
        unfold heapRcInc at hi'; simp only [beq_self_eq_true, ↓reduceIte] at hi'
        split at hi'
        · cases hi'; rfl
        · cases hi'
      exact hin
    · have hn' : (n == 0) = false := by simpa using hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte]
      have hb : ∀ a b, ρ a = some b → b < hO.nextAddr := fun a b e => (H.2.2.2.2.1 a b e).2
      exact OmniEval.mono (incOut_eval hX hn hl' hi' (heapRel_self H) (envRel_self_of_inRange hb hIR)
        (rjps_self_of_jsInR hb hJR) hin)
        (fun _ _ hq => liftO_orLift (fun a b e => hb a b (h0 a b e))
          (fun a b e => let ⟨a', ha'⟩ := hr a b e; hb a' b ha') hq)
  · cases hS

end LeanNative.Proofs.Passes.Own
