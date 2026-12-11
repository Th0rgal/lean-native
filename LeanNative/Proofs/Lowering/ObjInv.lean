import LeanNative.Proofs.Lowering.ObjCallBridge

/-!
# Track B (object lowering 21/n): the heap invariant `HInv` through `rcDec`

`HInv h` (`PtrsBelow ∧ RcBound ∧ KeysNodup ∧ cells.length ≤ decFuel`) is the heap side condition
of `CallSimO`. `rcDec_env_step` (#209) already re-establishes the last three. Here
`heapRcDec_preservesW` is a variant of `heapRcDec_preserves` whose write premise only covers
rc-only writes. That variant gives `heapRcDec_ptrs` (`PtrsBelow` and `nextAddr` survive
decrements), and so `rcDec_env_inv`: the `rcDec` step with the full `HInv` and `EnvPtrs`.
`heapRcDec_noop` covers the cases the lowering skips: a count of `0`, or a non-pointer
(scalar or unit) variable.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim
open LeanNative.Proofs.Lowering.RcSplit LeanNative.Proofs.Passes.HeapRename

/-- `heapRcDec_preserves` for properties that only survive rc-only writes. -/
theorem heapRcDec_preservesW (P : Heap → Prop)
    (hw : ∀ h b o k, h.lookup? b = some o → 1 ≤ k → P h → P (h.writeCell b { o with rc := k }))
    (he : ∀ h b o, h.lookup? b = some o → P h → P (h.eraseCell b)) (f : Nat) :
    (∀ h v n r, heapRcDecAux f h v n = some r → P h → P r) ∧
    (∀ vs h r, heapRcDecList f h vs = some r → P h → P r) := by
  have hL : ∀ f, (∀ h v n r, heapRcDecAux f h v n = some r → P h → P r) →
      ∀ vs h r, heapRcDecList f h vs = some r → P h → P r := by
    intro f hA vs
    induction vs with
    | nil => intro h r H hp; rw [decList_nil] at H; cases H; exact hp
    | cons v vs ih =>
      intro h r H hp
      rw [decList_cons] at H
      cases hx : heapRcDecAux f h v 1 with
      | none => simp [hx] at H
      | some h1 => simp only [hx, Option.bind_some] at H; exact ih _ _ H (hA _ _ _ _ hx hp)
  induction f with
  | zero =>
    have hA : ∀ h v n r, heapRcDecAux 0 h v n = some r → P h → P r := by
      intro h v n r H hp
      cases n with
      | zero => rw [decAux_zero] at H; split at H <;> simp_all
      | succ n =>
        cases v with
        | word => rw [decAux_word] at H; cases H; exact hp
        | imm => rw [decAux_imm] at H; cases H; exact hp
        | unit => rw [decAux_unit] at H; cases H; exact hp
        | ptr a =>
          rw [decAux_ptr] at H
          cases hl : h.lookup? a with
          | none => simp [hl] at H
          | some o =>
            simp only [hl, Option.bind_some] at H
            split at H
            · simp at H
            · split at H
              · rename_i hlt; cases H; exact hw _ _ _ _ hl (by omega) hp
              · simp at H
    exact ⟨hA, hL 0 hA⟩
  | succ f ih =>
    have hA : ∀ h v n r, heapRcDecAux (f + 1) h v n = some r → P h → P r := by
      intro h v n r H hp
      cases n with
      | zero => rw [decAux_zero] at H; split at H <;> simp_all
      | succ n =>
        cases v with
        | word => rw [decAux_word] at H; cases H; exact hp
        | imm => rw [decAux_imm] at H; cases H; exact hp
        | unit => rw [decAux_unit] at H; cases H; exact hp
        | ptr a =>
          rw [decAux_ptr] at H
          cases hl : h.lookup? a with
          | none => simp [hl] at H
          | some o =>
            simp only [hl, Option.bind_some] at H
            split at H
            · simp at H
            · split at H
              · rename_i hlt; cases H; exact hw _ _ _ _ hl (by omega) hp
              · exact ih.2 _ _ _ H (he _ _ _ hl hp)
    exact ⟨hA, hL (f + 1) hA⟩

/-- The pair `(nextAddr, PtrsBelow)` survives decrements. -/
theorem heapRcDec_ptrs {h h' : Heap} {v : Val} {n : Nat} (hd : heapRcDec h v n = some h') (hP : PtrsBelow h) :
    PtrsBelow h' ∧ h'.nextAddr = h.nextAddr := by
  have := (heapRcDec_preservesW (fun g => PtrsBelow g ∧ g.nextAddr = h.nextAddr)
    (fun g b o k hl hk ⟨hP, hN⟩ => by
      refine ⟨fun b' o' hl' => ?_, hN⟩
      rw [lookup_writeCell_iff _ _ _ _ _ hk] at hl'
      rcases hl' with ⟨rfl, rfl⟩ | ⟨-, hl'⟩
      · exact hP b' o hl
      · exact hP b' o' hl')
    (fun g b o _ ⟨hP, hN⟩ => ⟨fun b' o' hl' => hP b' o' (lookup_erase_some hl').1, hN⟩) h.cells.length).1
    h v n h' hd ⟨hP, rfl⟩
  exact this

/-- A decrement of `0`, or of a non-pointer, leaves the heap unchanged. -/
theorem heapRcDec_noop {h h' : Heap} {v : Val} {n : Nat} (hd : heapRcDec h v n = some h')
    (hn : n = 0 ∨ ∀ a, v ≠ .ptr a) : h' = h := by
  unfold heapRcDec at hd
  rcases hn with rfl | hv
  · rw [decAux_zero] at hd; split at hd <;> simp_all
  · cases n with
    | zero => rw [decAux_zero] at hd; split at hd <;> simp_all
    | succ n =>
      cases v with
      | word => rw [decAux_word] at hd; cases hd; rfl
      | imm => rw [decAux_imm] at hd; cases hd; rfl
      | unit => rw [decAux_unit] at hd; cases hd; rfl
      | ptr a => exact absurd rfl (hv a)

/-- **`rcDec src (n+1)` on an object variable, with the full heap invariant.** -/
theorem rcDec_env_inv {oracle : Oracle} (hS : ShimOwn oracle) (hMo : ShimMono oracle) {mod_ : LLVMModule}
    (hM : NoShimFns mod_) (k : Nat) {φ : AddrMap} {st st1 : LowerState} {env : VarEnv} {σ : ExecState}
    {src : VarId} {op : Operand} {i : LLVMInstr} {n : Nat} {h h' : Heap} {v : Val}
    (hE : EnvLLO φ st env σ) (hP : EnvPtrs env h.nextAddr) (hl : st.lookupVar? src = some (.obj, op))
    (he : emitRtCall st none .void "lean_native_rt_dec" [(.ptr 0, op)] = some (i, st1))
    (H : HeapMemS φ h σ.mem) (hI : HInv h) (hsv : env.lookup? src = some v)
    (hd : heapRcDec h v (n + 1) = some h') :
    ∃ σ', execInstrsBy (RC oracle mod_ k) σ (List.replicate (n + 1) i) = .inr σ' ∧
      HeapMemS φ h' σ'.mem ∧ HInv h' ∧ EnvLLO φ st1 env σ' ∧ EnvPtrs env h'.nextAddr ∧
      σ'.regs = σ.regs ∧ σ'.globals = σ.globals := by
  obtain ⟨hPB, hb, hk, hlen⟩ := hI
  obtain ⟨hPB', hN⟩ := heapRcDec_ptrs hd hPB
  obtain ⟨σ', hx, H', hb', hk', hlen', hE', hr, hg⟩ := rcDec_env_step hS hMo hM k hE hl he H hb hk hlen hsv hd
  exact ⟨σ', hx, H', ⟨hPB', hb', hk', hlen'⟩, hE', by rw [hN]; exact hP, hr, hg⟩

end LeanNative.Proofs.Lowering.ObjRel
