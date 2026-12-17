import LeanNative.Proofs.Lowering.ObjCallBridge

/-!
# Track B (object lowering 29/n): `MemFrame` for memory-free lowered callees

`MemFrame R ok` (calls to `ok` callees leave the memory unchanged) is the premise that lets
`callSimO_of_callSim` turn a scalar call simulation into an object one. Here it is discharged for the
module runner `runCallWith mod_ k · oracle` under any oracle, for a callee set `cl` closed in the
checked sense: every `cl` callee is a function of `mod_` whose instructions are memory-free
(`memFreeFn cl`: no `alloca`, `store` or `atomicrmw`, and calls only to `cl` callees). The check is a
Boolean on the lowered module.
-/

namespace LeanNative.Proofs.Lowering.ObjRel

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower LeanNative.Proofs.Lowering.LowerSim

/-- The integer instructions the scalar lowering emits, and calls to `cl` callees: none writes memory. -/
def memFreeI (cl : String → Bool) : LLVMInstr → Bool
  | .add .. | .sub .. | .mul .. | .and_ .. | .or_ .. | .xor .. => true
  | .udiv .. | .sdiv .. | .urem .. | .srem .. => true
  | .shl .. | .lshr .. | .ashr .. => true
  | .icmp .. | .zext .. | .sext .. | .trunc .. | .select .. => true
  | .call _ _ f .. => cl f
  | _ => false

/-- Every instruction of every block is memory-free. -/
def memFreeFn (cl : String → Bool) (fn : LLVMFn) : Bool := fn.blocks.all fun b => b.body.all (memFreeI cl)

/-- The memory of a step outcome is unchanged. -/
def KeepMem (σ : ExecState) : ExecOutcome ⊕ ExecState → Prop
  | .inr σ' => σ'.mem = σ.mem
  | .inl _ => True

theorem keep_ite {σ : ExecState} {d : RegName} (c : Prop) [Decidable c] (v1 v2 : LLVMVal) :
    KeepMem σ (if c then .inr (bindReg σ d v1) else .inr (bindReg σ d v2)) := by
  split <;> rfl

theorem keep_ite2 {σ : ExecState} {d : RegName} (c1 c2 : Prop) [Decidable c1] [Decidable c2] (v1 v2 v3 : LLVMVal) :
    KeepMem σ (if c1 then .inr (bindReg σ d v1) else if c2 then .inr (bindReg σ d v2) else .inr (bindReg σ d v3)) := by
  split
  · rfl
  · split <;> rfl

theorem binResult_keep (dst σ w fl a b k) : KeepMem σ (binResult dst σ w fl a b k) := by
  unfold binResult
  split
  · rfl
  · rfl
  · split
    · split
      · (try dsimp only); exact keep_ite ..
      · trivial
    · trivial
  · trivial

theorem divOrRem_keep (dst σ w ex a b s r) : KeepMem σ (divOrRem dst σ w ex a b s r) := by
  unfold divOrRem
  split
  · trivial
  · split
    · dsimp only
      split
      · trivial
      · split
        · split <;> first | trivial | rfl
        · split
          · (try dsimp only); split
            · trivial
            · exact keep_ite ..
          · trivial
        · trivial
    · trivial
  · trivial

theorem shiftResult_keep (dst σ w fl ex a b k) : KeepMem σ (shiftResult dst σ w fl ex a b k) := by
  unfold shiftResult
  split
  · rfl
  · rfl
  · split
    · split
      · (try dsimp only); split
        · rfl
        · exact keep_ite2 ..
      · trivial
    · trivial
  · trivial

theorem step_keep {cl : String → Bool} {R : RunCall}
    (hR : ∀ σ d c t f a, cl f = true → KeepMem σ (R σ d c t f a))
    (σ : ExecState) (ins : LLVMInstr) (hm : memFreeI cl ins = true) : KeepMem σ (stepInstrBy R σ ins) := by
  cases ins <;> simp only [memFreeI, Bool.false_eq_true] at hm
  case call d t f args cc _ _ => exact hR _ _ _ _ _ _ hm
  all_goals first
    | (simp only [stepInstrBy]; exact binResult_keep ..)
    | (simp only [stepInstrBy]; exact divOrRem_keep ..)
    | (simp only [stepInstrBy]; exact shiftResult_keep ..)
    | (simp only [stepInstrBy]; repeat' split
       all_goals simp [KeepMem, bindReg])

theorem instrs_keep {cl : String → Bool} {R : RunCall}
    (hR : ∀ σ d c t f a, cl f = true → KeepMem σ (R σ d c t f a)) :
    ∀ (σ : ExecState) (is : List LLVMInstr), is.all (memFreeI cl) = true → KeepMem σ (execInstrsBy R σ is)
  | σ, [], _ => rfl
  | σ, i :: is, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hs := step_keep hR σ i h.1
    simp only [execInstrsBy]
    split
    · trivial
    · rename_i σ' he
      rw [he] at hs
      have := instrs_keep hR σ' is h.2
      revert this; cases execInstrsBy R σ' is <;> simp_all [KeepMem]

theorem commitPhis_mem (σ : ExecState) : ∀ bs, (commitPhis σ bs).mem = σ.mem := by
  intro bs
  induction bs generalizing σ with
  | nil => rfl
  | cons b bs ih => exact (ih (bindReg σ b.1 b.2)).trans rfl

theorem bindArgs_mem : ∀ (σ : ExecState) ps args σ', bindArgs σ ps args = some σ' → σ'.mem = σ.mem
  | σ, [], [], σ', h => by simp [bindArgs] at h; rw [h]
  | σ, p :: ps, v :: vs, σ', h => (bindArgs_mem _ ps vs σ' h).trans rfl
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by simp [bindArgs] at h

/-- A memory-free function body returns the memory it started with. -/
theorem block_mem {cl : String → Bool} {R : RunCall}
    (hR : ∀ σ d c t f a, cl f = true → KeepMem σ (R σ d c t f a)) {fn : LLVMFn} (hF : memFreeFn cl fn = true) :
    ∀ n σ blk, blk ∈ fn.blocks → ∀ rv mem', execBlockBy R fn n σ blk = .returned rv mem' → mem' = σ.mem
  | 0, _, _, _, _, _, h => by simp [execBlockBy] at h
  | n + 1, σ, blk, hb, rv, mem', h => by
    have hall : blk.body.all (memFreeI cl) = true := List.all_eq_true.mp hF blk hb
    have hk := instrs_keep hR (commitPhis σ (evalPhis σ σ.prevBlock blk.phis)) blk.body hall
    have hpm := commitPhis_mem σ (evalPhis σ σ.prevBlock blk.phis)
    simp only [execBlockBy] at h
    split at h
    · simp at h; rw [← h.2, hpm]
    · simp at h
    · simp at h
    · rename_i σ' he
      rw [he] at hk
      simp only [KeepMem] at hk
      have hnext : ∀ lbl next, findBlock fn lbl = some next → next ∈ fn.blocks :=
        fun lbl next hf => List.mem_of_find?_eq_some hf
      split at h
      · split at h
        · simp at h
        · rename_i next hf
          rw [block_mem hR hF n _ next (hnext _ _ hf) rv mem' h]; simp [hk, hpm]
      · split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i next hf
            rw [block_mem hR hF n _ next (hnext _ _ hf) rv mem' h]; simp [hk, hpm]
        · simp at h
      · split at h
        · simp at h
        · split at h
          · split at h
            · simp at h
            · rename_i next hf
              rw [block_mem hR hF n _ next (hnext _ _ hf) rv mem' h]; simp [hk, hpm]
          · simp at h
        · simp at h
      · simp at h; rw [← h.2, hk, hpm]
      · simp at h; rw [← h.2, hk, hpm]
      · simp at h

/-- **`MemFrame` for the module runner.** If every `cl` callee is a memory-free function of `mod_`,
    calls to `cl` callees leave the memory unchanged, at every fuel and under every oracle. -/
theorem memFrame_run {mod_ : LLVMModule} {oracle : Oracle} {cl : String → Bool}
    (hS : ∀ f, cl f = true → ∃ fn, mod_.fns.find? (·.name == f) = some fn ∧ memFreeFn cl fn = true) :
    ∀ k σ d c t f a, cl f = true → KeepMem σ (runCallWith mod_ k σ d c t f a oracle)
  | 0, σ, d, c, t, f, a, _ => by
    simp only [runCallWith]
    split
    · trivial
    · split
      · split <;> rfl
      · trivial
  | k + 1, σ, d, c, t, f, a, hf => by
    obtain ⟨fn, hfn, hF⟩ := hS f hf
    simp only [runCallWith]
    split
    · trivial
    · split
      · split <;> rfl
      · rw [hfn]
        simp only
        split
        · trivial
        · split
          · trivial
          · rename_i entry rest hbl
            split
            · trivial
            · rename_i σc hσc
              have hent : entry ∈ fn.blocks := by rw [hbl]; simp
              split
              · rename_i rv mem' he
                have hm := block_mem (memFrame_run hS k) hF (k + 1) σc entry hent rv mem' he
                have hc := bindArgs_mem _ _ _ _ hσc
                simp only at hc
                split
                · simp [KeepMem, hm, hc]
                · split
                  · simp [KeepMem, bindReg, hm, hc]
                  · split <;> simp [KeepMem, bindReg, hm, hc]
              · trivial
              · trivial

theorem memFrame_RC {mod_ : LLVMModule} {oracle : Oracle} {cl : String → Bool}
    (hS : ∀ f, cl f = true → ∃ fn, mod_.fns.find? (·.name == f) = some fn ∧ memFreeFn cl fn = true) (k : Nat) :
    MemFrame (RC oracle mod_ k) cl := by
  intro σ r ty f lvs σ' hf h
  have := memFrame_run (oracle := oracle) hS (k + 1) σ (some r) .ccc ty f lvs hf
  unfold RC at h; rw [h] at this; exact this

end LeanNative.Proofs.Lowering.ObjRel
