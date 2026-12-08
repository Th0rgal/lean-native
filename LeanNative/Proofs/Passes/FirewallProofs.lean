import LeanNative.Transform.Firewall

/-!
# Soundness of WHNF Firewalls, Cutpoints, Branch Eliminators & `runPow2` Fuel
(`LeanNative.Proofs.Passes.FirewallProofs`)

1. `Firewall.iff` / `Firewall.mono`: sealing is logically transparent and respects `↔`.
2. `IndexedCut.chain_sound`: chained cutpoints establish the invariant at every index.
3. `ite_elim_imp_sound` / `bool_cond_elim_sound`: the branch eliminators are complete (`↔`).
4. `runPow2_eq_iterN` / `runPow2Opt_eq_iterNOpt`: binary-doubling fuel is exactly `2 ^ k` linear
   steps, with fixed-point stability, plus positive / negative reachability witnesses.
-/

namespace LeanNative.Proofs.Passes

open LeanNative.Transform

theorem Firewall.iff (tag : String) (P : Prop) : Firewall tag P ↔ P :=
  ⟨Firewall.unseal, Firewall.seal tag⟩

theorem Firewall.mono {tag : String} {P Q : Prop} (h : P ↔ Q) :
    Firewall tag P ↔ Firewall tag Q :=
  ⟨Firewall.map h.mp, Firewall.map h.mpr⟩

theorem IndexedCut.chain_sound {P : Nat → Prop} (step : ∀ i, P i → P (i + 1)) (h0 : P 0)
    (n : Nat) : P n :=
  (IndexedCut.cut_chain step ⟨h0⟩ n).out

theorem ite_elim_imp_sound {c : Prop} [Decidable c] {α : Sort _} (Q : α → Prop) (t e : α) :
    Q (if c then t else e) ↔ (c → Q t) ∧ (¬c → Q e) := by
  refine ⟨fun h => ⟨fun hc => ?_, fun hc => ?_⟩, fun h => ite_elim_imp h.1 h.2⟩
  · simpa [hc] using h
  · simpa [hc] using h

theorem bool_cond_elim_sound {α : Sort _} (Q : α → Prop) (b : Bool) (t e : α) :
    Q (cond b t e) ↔ (b = true → Q t) ∧ (b = false → Q e) := by
  refine ⟨fun h => ⟨fun hb => ?_, fun hb => ?_⟩, fun h => bool_cond_elim h.1 h.2⟩
  · rwa [hb] at h
  · rwa [hb] at h

/-! ## `runPow2` fuel against linear iteration -/

/-- Linear reference fuel: apply `step` exactly `n` times. -/
def iterN {α : Type} (step : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterN step n (step x)

/-- Linear reference fuel for fallible transitions. -/
def iterNOpt {α : Type} (step : α → Option α) : Nat → α → Option α
  | 0, x => some x
  | n + 1, x => (step x).bind (iterNOpt step n)

theorem iterN_add {α : Type} (step : α → α) (m n : Nat) (x : α) :
    iterN step (m + n) x = iterN step n (iterN step m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact ih (step x)

theorem iterNOpt_add {α : Type} (step : α → Option α) (m n : Nat) (x : α) :
    iterNOpt step (m + n) x = (iterNOpt step m x).bind (iterNOpt step n) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    show (step x).bind (iterNOpt step (m + n)) = ((step x).bind (iterNOpt step m)).bind _
    cases step x with
    | none => rfl
    | some y => exact ih y

theorem runPow2_succ {α : Type} (step : α → α) (k : Nat) (x : α) :
    runPow2 step (k + 1) x = runPow2 step k (runPow2 step k x) := rfl

theorem runPow2Opt_succ {α : Type} (step : α → Option α) (k : Nat) (x : α) :
    runPow2Opt step (k + 1) x = (runPow2Opt step k x).bind (runPow2Opt step k) := rfl

theorem runPow2_eq_iterN {α : Type} (step : α → α) (k : Nat) (x : α) :
    runPow2 step k x = iterN step (2 ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [runPow2_succ, ih, ih, Nat.pow_succ, Nat.mul_two, iterN_add]

theorem runPow2Opt_eq_iterNOpt {α : Type} (step : α → Option α) (k : Nat) (x : α) :
    runPow2Opt step k x = iterNOpt step (2 ^ k) x := by
  induction k generalizing x with
  | zero => show step x = (step x).bind some; cases step x <;> rfl
  | succ k ih =>
    have hf : runPow2Opt step k = iterNOpt step (2 ^ k) := funext ih
    rw [runPow2Opt_succ, hf, Nat.pow_succ, Nat.mul_two, iterNOpt_add]

theorem iterNOpt_fixed {α : Type} (step : α → Option α) {x : α} (hx : step x = some x)
    (n : Nat) : iterNOpt step n x = some x := by
  induction n with
  | zero => rfl
  | succ n ih => show (step x).bind _ = _; rw [hx]; exact ih

/-- Fixed-point stability: a state with `step x = some x` is preserved by any doubling fuel. -/
theorem runPow2Opt_fixed {α : Type} (step : α → Option α) {x : α} (hx : step x = some x)
    (k : Nat) : runPow2Opt step k x = some x := by
  rw [runPow2Opt_eq_iterNOpt, iterNOpt_fixed step hx]

theorem iterN_succ_count (n x : Nat) : iterN (· + 1) n x = x + n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => show iterN (· + 1) n (x + 1) = _; rw [ih]; omega

/-- Positive witness: depth-10 binary-doubling fuel reaches state `1024`. -/
theorem runPow2_reaches_1024 : runPow2 (· + 1) 10 0 = 1024 := by
  rw [runPow2_eq_iterN, iterN_succ_count]

/-- Negative witness: depth-10 linear fuel cannot reach state `1024`. -/
theorem iterN_misses_1024 : iterN (· + 1) 10 0 ≠ 1024 := by
  rw [iterN_succ_count]; decide

end LeanNative.Proofs.Passes
