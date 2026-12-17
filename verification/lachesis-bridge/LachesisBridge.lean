import Lean
import LachesisBridge.MirroredModel
import LachesisBridge.Bridge

/-!
# `LachesisBridge` Root & Kernel Axiom Audit

Verifies at compile time that every Wave 1 bridged theorem depends ONLY on the
standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`)
with no `sorryAx`, no `Lean.ofReduceBool`, and no `Lean.trustCompiler`.
-/

namespace LachesisBridge.Audit

open Lean Elab Command

/-- The bridged theorems audited by `#verify_lachesis_bridge_axioms`: the translation, barrier
step, reachability and barrier-necessity facts of `Bridge.lean`, plus the re-exported root spec-lock
theorems. -/
def bridgedTheorems : List Name :=
  [ ``LachesisBridge.barExchangeKernel_eval
  , ``LachesisBridge.dropBarExchangeKernel_race
  , ``LachesisBridge.mapDoubleKernel_eval
  , ``LachesisBridge.drf_cta_serial_equivalence
  , ``LachesisBridge.exchange_body_order
  , ``LachesisBridge.drop_body_order
  , ``LachesisBridge.double_body_order
  , ``LachesisBridge.exchange_bridge
  , ``LachesisBridge.exchange_bar_at
  , ``LachesisBridge.drop_code_differs
  , ``LachesisBridge.exchange_no_cancel
  , ``LachesisBridge.exchange_bar_step
  , ``LachesisBridge.geometry
  , ``LachesisBridge.footprint
  , ``LachesisBridge.proper_step
  , ``LachesisBridge.exchange_fit
  , ``LachesisBridge.lanes
  , ``LachesisBridge.invariant
  , ``LachesisBridge.exchange_prefix_run
  , ``LachesisBridge.shared_data
  , ``LachesisBridge.Trace.phases
  , ``LachesisBridge.traces_of
  , ``LachesisBridge.Traces.phased
  , ``LachesisBridge.exchange_defined
  , ``LachesisBridge.Trace.published
  , ``LachesisBridge.Trace.shape
  , ``LachesisBridge.event_shape
  , ``LachesisBridge.owner
  , ``LachesisBridge.exchange_drf
  , ``LachesisBridge.exchange_initialized
  , ``LachesisBridge.exchange_safe
  , ``LachesisBridge.exchange_realizable
  , ``LachesisBridge.exchange_serial
  , ``LachesisBridge.drop_runs
  , ``LachesisBridge.drop_phased
  , ``LachesisBridge.drop_canon
  , ``LachesisBridge.drop_events
  , ``LachesisBridge.drop_admitted
  , ``LachesisBridge.drop_race
  , ``LachesisBridge.drop_unsafe
  ]

theorem bridgedTheorems_nodup : bridgedTheorems.Nodup := by
  decide

def minAuditedTheorems : Nat := 8

theorem bridgedTheorems_length_ge : bridgedTheorems.length >= minAuditedTheorems := by
  decide

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

elab "#verify_lachesis_bridge_axioms" : command => do
  let env ← getEnv
  if bridgedTheorems.length < minAuditedTheorems then
    throwError "Expected at least {minAuditedTheorems} bridged theorems, found {bridgedTheorems.length}"
  let mut seen : List Name := []
  for thm in bridgedTheorems do
    if seen.contains thm then
      throwError "Duplicate bridged theorem {thm} in bridgedTheorems"
    seen := thm :: seen
    let some _ := env.find? thm
      | throwError "Missing bridged theorem {thm}"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      if !allowedAxioms.contains ax then
        throwError "Forbidden axiom {ax} in theorem {thm} (found {axs})"
  logInfo m!"[lachesis-bridge] Verified {bridgedTheorems.length} bridged theorems (zero non-standard axioms)"

#verify_lachesis_bridge_axioms

end LachesisBridge.Audit
