import LeanNative.Proofs.Countdown.Checked
import LeanNative.Proofs.Countdown.Scalar

/-!
# Countdown bridge (`LeanNative.Proofs.Countdown.Bridge`)

Links the two isolated countdown results:

* `Checked.checked_dispatch` — the LLVM-AST model of the candidate accepted by
  `check slow true step` returns `Fold.countdown step n s` (a `BitVec 64` fold) on the odd
  (tagged scalar) path, with memory unchanged;
* `rrun_correct` (Scalar) — the tagged reference machine over `UInt64` halts with
  `srcFold step' n a` and an unchanged abstract heap.

The scalar step is instantiated with the checked word expression itself,
`wordStep step a i = UInt64.ofBitVec (step.denote a.toBitVec i.toBitVec)`, and
`srcFold_wordStep` shows that the scalar fold agrees with `Fold.countdown` for every trip
count and seed. `bridge_dispatch` then states, for every accepted candidate, every `n < 2^63`
and every `UInt64` seed, that both models produce the same value, the LLVM model preserves
memory, and the reference model preserves the heap.

Scope: statements about these two executable models only. Nothing here is a claim about the
production compiler, generated machine code, or the Lean runtime ABI. No execution outcome is
assumed: the call handler, slow function, step, starting state (beyond the two argument
lookups), extra fuel and heap are arbitrary.
-/

namespace LeanNative.Countdown.Bridge

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Entry (entryBlock)
open LeanNative.Countdown.Loop (RunCall)
open LeanNative.Countdown.Dispatch (dispatchFn)

/-- The scalar reference step induced by a checked word expression. -/
def wordStep (step : WordExpr) (a i : UInt64) : UInt64 :=
  UInt64.ofBitVec (step.denote a.toBitVec i.toBitVec)

/-- `UInt64.ofNat` and `BitVec.ofNat 64` agree on every natural number. -/
theorem ofNat_toBitVec (n : Nat) : (UInt64.ofNat n).toBitVec = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toNat_toBitVec, UInt64.toNat_ofNat', BitVec.toNat_ofNat]

/-- **Fold agreement.** The `UInt64` reference fold with `wordStep step` is the
`BitVec 64` countdown fold, for every trip count and seed. -/
theorem srcFold_wordStep (step : WordExpr) :
    ∀ (n : Nat) (a : UInt64),
      (srcFold (wordStep step) n a).toBitVec = Fold.countdown step n a.toBitVec
  | 0, _ => rfl
  | n + 1, a => by
      simp only [srcFold, Fold.countdown]
      rw [srcFold_wordStep step n]
      simp [wordStep, ofNat_toBitVec]

/-- The tagged pointer word used by the LLVM model is the scalar model's `box n`. -/
theorem box_toBitVec (n : Nat) : (box n).toBitVec = BitVec.ofNat 64 (2 * n + 1) := by
  rw [box, ofNat_toBitVec]

/-- **Bridge.** For every candidate accepted by `check slow true step`, the odd (tagged
scalar) path of the LLVM-AST model and the tagged `UInt64` reference machine instantiated
with `wordStep step` compute the same value for every `n < 2^63` and every `UInt64` seed;
the LLVM model leaves memory unchanged and the reference machine halts with its heap
unchanged. The even path is the one-step hand-off of `checked_dispatch`, restated verbatim. -/
theorem bridge_dispatch {slow candidate : LLVMFn} {step : WordExpr}
    (h : check slow true step candidate = some true) :
    ∃ p sd b rest, slow.params = [p, sd] ∧ candidate = dispatchFn slow p.name sd.name step ∧
      candidate.blocks.head? = some (entryBlock p.name) ∧
      slow.blocks = b :: rest ∧ b.label = "entry" ∧
      (∀ (rc : RunCall) (n k fuel : Nat) (seed : UInt64) (hp : Heap) (st : ExecState),
        n < 2 ^ 63 → n + 2 ≤ fuel →
        lookupReg st p.name = some (.ptr (box n).toBitVec) →
        lookupReg st sd.name = some (.bits .i64 seed.toBitVec) →
        execBlockBy rc candidate (2 * n + 4 + k) st (entryBlock p.name) =
            .returned (some (.bits .i64
              (rrun (wordStep step) fuel (init (box n) seed hp)).acc.toBitVec)) st.mem ∧
          (rrun (wordStep step) fuel (init (box n) seed hp)).pc = .halt ∧
          (rrun (wordStep step) fuel (init (box n) seed hp)).acc =
            srcFold (wordStep step) n seed ∧
          (rrun (wordStep step) fuel (init (box n) seed hp)).acc.toBitVec =
            Fold.countdown step n seed.toBitVec ∧
          (rrun (wordStep step) fuel (init (box n) seed hp)).heap = hp) ∧
      (∀ (rc : RunCall) (m : Nat) (st : ExecState) (pv : BitVec 64),
        lookupReg st p.name = some (.ptr pv) → pv.getLsbD 0 = false →
        ∃ st', execBlockBy rc candidate (m + 1) st (entryBlock p.name) =
            execBlockBy rc candidate m st' b ∧
          st'.mem = st.mem ∧ st'.globals = st.globals ∧ st'.prevBlock = some "cd.entry" ∧
          lookupReg st' p.name = lookupReg st p.name ∧
          lookupReg st' sd.name = lookupReg st sd.name) := by
  obtain ⟨p, sd, b, rest, hpar, hc, hhead, hslow, hb, hodd, hev⟩ := Checked.checked_dispatch h
  refine ⟨p, sd, b, rest, hpar, hc, hhead, hslow, hb, ?_, hev⟩
  intro rc n k fuel seed hp st hn hf hptr hseed
  obtain ⟨hpc, hacc, hheap⟩ := rrun_correct (wordStep step) hn seed hp fuel hf
  rw [box_toBitVec] at hptr
  have hfold := srcFold_wordStep step n seed
  refine ⟨?_, hpc, hacc, ?_, hheap⟩
  · rw [hacc, hfold]; exact hodd rc n k seed.toBitVec st hn hptr hseed
  · rw [hacc, hfold]

end LeanNative.Countdown.Bridge

#print axioms LeanNative.Countdown.Bridge.ofNat_toBitVec
#print axioms LeanNative.Countdown.Bridge.srcFold_wordStep
#print axioms LeanNative.Countdown.Bridge.box_toBitVec
#print axioms LeanNative.Countdown.Bridge.bridge_dispatch
