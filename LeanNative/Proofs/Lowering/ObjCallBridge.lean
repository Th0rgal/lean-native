import LeanNative.Proofs.Lowering.ObjCall

/-!
# Track B (object lowering 20/n): `CallSimO` from the scalar `CallSim`

An object caller often calls a scalar callee (the `___boxed` wrappers unbox, call the scalar
function, then box the result). `callSimO_of_callSim` derives `CallSimO` for such callees from the
scalar `CallSim` (what `callsim_ind` provides) plus one frame fact, `MemFrame R ok`: a call to an
`ok` callee returns with the caller's memory unchanged. The scalar call semantics already keeps the
source heap (`Qmid v h`), so `h' = h` and `φ' = φ`.

The signature premise says that every LNIR type with the same LLVM type as a parameter or result
type of an `ok` callee satisfies `tp` and is not `.obj`. Then the caller's argument and result types
are scalar or unit, and `TysO φ` reduces to `TysLL` (`tysO_tysLL`).
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim

/-- Calls to `ok` callees leave the caller's memory unchanged. -/
def MemFrame (R : RunCall) (ok : String → Bool) : Prop :=
  ∀ σ r ty f lvs σ', ok f = true → R σ (some r) .ccc ty f lvs = .inr σ' → σ'.mem = σ.mem

theorem vrel_of_nonobj {φ : AddrMap} {ty : LNIRType} {v : Val} {lv : LLVMVal} (hty : ty ≠ .obj)
    (h1 : ValLL ty v lv) (h2 : ValNorm v) : VRel φ ty v lv := by
  cases ty with
  | obj => exact absurd rfl hty
  | scalar s => exact ⟨h1, h2⟩
  | unit => exact ⟨h1, h2⟩

theorem tysO_tysLL {φ : AddrMap} : ∀ (tys : List LNIRType) (vals : List Val) (lvs : List LLVMVal),
    (∀ t ∈ tys, t ≠ .obj) → TysO φ tys vals lvs → TysLL tys vals lvs
  | [], [], [], _, _ => trivial
  | t :: ts, v :: vs, a :: as, hn, ⟨h1, h2⟩ => by
    have ht : t ≠ .obj := hn t (by simp)
    have hr := tysO_tysLL ts vs as (fun t' ht' => hn t' (by simp [ht'])) h2
    cases t with
    | obj => exact absurd rfl ht
    | scalar s => exact ⟨h1.1, h1.2, hr⟩
    | unit => exact ⟨h1.1, h1.2, hr⟩
  | [], _ :: _, _, _, h => h.elim
  | [], [], _ :: _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem mem_of_map_eq {f : LNIRType → LLVMType} : ∀ (ps ts : List LNIRType), ps.map f = ts.map f →
    ∀ t ∈ ts, ∃ p ∈ ps, f t = f p
  | [], [], _, t, ht => by simp at ht
  | p :: ps, t' :: ts, h, t, ht => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨p, by simp, h.1.symm⟩
    · obtain ⟨q, hq, e⟩ := mem_of_map_eq ps ts h.2 t ht
      exact ⟨q, by simp [hq], e⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

/-- **`CallSimO` for scalar callees, from `CallSim` and `MemFrame`.** -/
theorem callSimO_of_callSim {R : RunCall} {prog : ProgEnv} {tp : LNIRType → Bool} {ok : String → Bool}
    {L : List (String × List LNIRType × LNIRType)} (HC : CallSim R prog tp ok L) (hMF : MemFrame R ok)
    (hsig : ∀ f f' pTys rTy, ok f = true → L.find? (·.1 == f) = some (f', pTys, rTy) →
      ∀ t, (t ∈ pTys ∨ t = rTy) → ∀ t', llvmTypeOfLNIR t' = llvmTypeOfLNIR t → tp t' = true ∧ t' ≠ .obj) :
    CallSimO R prog ok L := by
  intro φ σ r ty f f' pTys rTy tys vals h Qmid lvs hok hL hpt hrt H hI htl hcs
  have hT : ∀ t ∈ tys, tp t = true ∧ t ≠ .obj := by
    intro t ht
    obtain ⟨p, hp, e⟩ := mem_of_map_eq pTys tys hpt t ht
    exact hsig f f' pTys rTy hok hL p (Or.inl hp) t e
  have hty := hsig f f' pTys rTy hok hL rTy (Or.inr rfl) ty hrt.symm
  obtain ⟨lv, mem', v, hR, hQ, hvl, hvn⟩ := HC σ r ty f f' pTys rTy tys vals h Qmid lvs hok hL hpt hrt
    (fun t ht => (hT t ht).1) hty.1 (tysO_tysLL tys vals lvs (fun t ht => (hT t ht).2) htl) hcs
  have hm : mem' = σ.mem := hMF σ r _ f lvs _ hok hR
  subst hm
  refine ⟨lv, σ.mem, v, h, φ, hR, hQ, H, hI, Nat.le_refl _, fun _ _ => rfl, vrel_of_nonobj hty.2 hvl hvn, ?_⟩
  intro c hc
  subst hc
  cases ty <;> simp [ValLL] at hvl

end LeanNative.Proofs.Lowering.ObjRel
