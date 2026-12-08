/-!
# WHNF / Rewrite Firewalls & `@Nat.rec` Binary-Doubling Fuel (`LeanNative.Transform.Firewall`)

Pure `Init` proof-engineering combinators for pass and lowering proofs:
1. `Firewall tag P`: a tagged one-field `Prop` wrapper. `simp` and `whnf` never look through a
   structure, so a large obligation `P` stays folded until explicitly unpacked with `Firewall.unseal`.
2. `IndexedCut idx P`: a numbered cutpoint barrier for compositional join-point / loop simulation.
3. `ite_elim_imp`, `dite_elim_imp`, `bool_cond_elim`: goal-directed branch eliminators that split an
   `if` / `cond` goal by case analysis on the decision instance, without reducing the guard inside
   either branch.
4. `runPow2` / `runPow2Opt`: `@Nat.rec` fuel runners reaching `2 ^ k` steps at recursion depth `k`.
-/

namespace LeanNative.Transform

/-- Tagged one-field `Prop` wrapper blocking `simp` / `whnf` from unfolding `P`. -/
structure Firewall (tag : String) (P : Prop) : Prop where
  intro ::
  out : P

/-- Numbered cutpoint barrier for compositional join-point / loop simulation proofs. -/
structure IndexedCut (idx : Nat) (P : Prop) : Prop where
  intro ::
  out : P

namespace Firewall

theorem «seal» (tag : String) {P : Prop} (h : P) : Firewall tag P := ⟨h⟩

theorem «unseal» {tag : String} {P : Prop} (h : Firewall tag P) : P := h.out

theorem map {tag : String} {P Q : Prop} (f : P → Q) (h : Firewall tag P) : Firewall tag Q :=
  ⟨f h.out⟩

end Firewall

namespace IndexedCut

/-- Advance cutpoint `idx` to `idx + 1` through a single simulation step. -/
theorem cut_step {idx : Nat} {P Q : Prop} (h : IndexedCut idx P) (f : P → Q) :
    IndexedCut (idx + 1) Q :=
  ⟨f h.out⟩

/-- Chain per-cutpoint steps from cutpoint `0` to every cutpoint `n`. -/
theorem cut_chain {P : Nat → Prop} (step : ∀ i, P i → P (i + 1))
    (h0 : IndexedCut 0 (P 0)) : ∀ n, IndexedCut n (P n)
  | 0 => h0
  | n + 1 => cut_step (cut_chain step h0 n) (step n)

end IndexedCut

/-- Split an `if` goal on the decision instance; the guard is never reduced inside `t` / `e`. -/
theorem ite_elim_imp {c : Prop} [inst : Decidable c] {α : Sort _} {Q : α → Prop} {t e : α}
    (ht : c → Q t) (he : ¬c → Q e) : Q (if c then t else e) := by
  cases inst with
  | isTrue h => exact ht h
  | isFalse h => exact he h

/-- Dependent `if` eliminator. -/
theorem dite_elim_imp {c : Prop} [inst : Decidable c] {α : Sort _} {Q : α → Prop}
    {t : c → α} {e : ¬c → α} (ht : ∀ h, Q (t h)) (he : ∀ h, Q (e h)) :
    Q (if h : c then t h else e h) := by
  cases inst with
  | isTrue h => exact ht h
  | isFalse h => exact he h

/-- Boolean `cond` eliminator. -/
theorem bool_cond_elim {α : Sort _} {Q : α → Prop} {b : Bool} {t e : α}
    (ht : b = true → Q t) (he : b = false → Q e) : Q (cond b t e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

/-- Apply `step` exactly `2 ^ k` times with recursion depth `k` (pure `@Nat.rec`). -/
def runPow2 {α : Type} (step : α → α) (k : Nat) (init : α) : α :=
  (@Nat.rec (fun _ => α → α) step (fun _ ih => fun x => ih (ih x)) k) init

/-- Fallible-transition variant of `runPow2`: short-circuits on the first `none`. -/
def runPow2Opt {α : Type} (step : α → Option α) (k : Nat) (init : α) : Option α :=
  (@Nat.rec (fun _ => α → Option α) step (fun _ ih => fun x => (ih x).bind ih) k) init

end LeanNative.Transform
