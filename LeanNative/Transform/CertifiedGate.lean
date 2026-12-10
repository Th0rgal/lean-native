/-!
# Witness-Size-Bounded Checked Producer (`LeanNative.Transform.CertifiedGate`)

An untrusted producer (e-graph saturation, rewrite search) emits a candidate `α` plus a witness
`ω`. `evalGate` rejects any witness larger than `maxWitnessSize` *before* running `check`, so
an adversarial producer cannot make the checker do unbounded work. `withFallback` returns the
candidate only when the gate accepts it, and the unoptimized `input` otherwise. `withAdmission`
additionally requires an external admission (the benchmark gate) before the checker runs.
-/

namespace LeanNative.Transform

/-- A checker for candidates `α` justified by witnesses `ω`, with a witness-size budget. -/
structure CertifiedGate (α ω : Type) where
  maxWitnessSize : Nat
  witnessSize : ω → Nat
  check : α → ω → α → Bool

namespace CertifiedGate

variable {α ω : Type}

/-- Accept `cand` for `input` iff the witness fits the budget and `check` accepts it. -/
def evalGate (g : CertifiedGate α ω) (input : α) (w : ω) (cand : α) : Option α :=
  if g.witnessSize w > g.maxWitnessSize then none
  else if g.check input w cand then some cand else none

/-- The accepted candidate, or `input` unchanged when the gate rejects it. -/
def withFallback (g : CertifiedGate α ω) (input : α) (w : ω) (cand : α) : α :=
  (g.evalGate input w cand).getD input

/-- `withFallback` behind an external admission decision (e.g. the Wave 3 benchmark gate): the
checker only runs once `allowed` holds, and `input` is returned unchanged otherwise. -/
def withAdmission (g : CertifiedGate α ω) (allowed : Bool) (input : α) (w : ω) (cand : α) : α :=
  if allowed then g.withFallback input w cand else input

end CertifiedGate

end LeanNative.Transform
