import Lean4LeanBridge.Agreement
import Lean

/-!
# `Lean4LeanBridge` Root & Kernel Axiom Audit

Verifies at compile time that the `ExprDenote` ↔ `Lean4Lean.VExpr`/`VLevel` translation
and structural agreement theorems in `Lean4LeanBridge.Agreement` depend ONLY on standard
Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) with `0 sorryAx`,
`0 Lean.ofReduceBool`, and `0 Lean.trustCompiler`.
-/

namespace Lean4LeanBridge.Audit

open Lean Elab Command

def bridgedTheorems : List Name :=
  [ ``Lean4LeanBridge.valueTypeNames_nodup
  , ``Lean4LeanBridge.valueTypeNames_length
  , ``Lean4LeanBridge.vAppN_nil
  , ``Lean4LeanBridge.vAppN_cons
  , ``Lean4LeanBridge.vAppN_append
  , ``Lean4LeanBridge.toVLevel_ofLevel
  , ``Lean4LeanBridge.toVLevels_ofLevel
  , ``Lean4LeanBridge.toVLevels_none_of_none
  , ``Lean4LeanBridge.toVLevels_length
  , ``Lean4LeanBridge.toVLevels_wf
  , ``Lean4LeanBridge.toVLevel_zero
  , ``Lean4LeanBridge.toVLevel_succ
  , ``Lean4LeanBridge.toVLevels_nil
  , ``Lean4LeanBridge.toVLevels_cons
  , ``Lean4LeanBridge.toVLevels_u64_wf
  , ``Lean4LeanBridge.toVLevel_ofLevel_zero
  , ``Lean4LeanBridge.toVLevel_ofLevel_one
  , ``Lean4LeanBridge.toVExpr_const_nil
  , ``Lean4LeanBridge.toVExpr_bvar
  , ``Lean4LeanBridge.toVExpr_app_eq
  , ``Lean4LeanBridge.toVExpr_lam_eq
  , ``Lean4LeanBridge.toVExpr_forallE_eq
  , ``Lean4LeanBridge.toVExpr_mdata
  , ``Lean4LeanBridge.toVExpr_letE_eq
  , ``Lean4LeanBridge.toVExpr_true
  , ``Lean4LeanBridge.toVExpr_false
  , ``Lean4LeanBridge.toVExpr_sort
  , ``Lean4LeanBridge.toVExpr_lit
  , ``Lean4LeanBridge.toVExpr_proj
  , ``Lean4LeanBridge.toVExpr_mvar
  , ``Lean4LeanBridge.toVExpr_fvar
  , ``Lean4LeanBridge.toVExpr_isSome_of_ne_none
  , ``Lean4LeanBridge.toVExpr_some_of_const
  , ``Lean4LeanBridge.toVExpr_const_ofLevels
  , ``Lean4LeanBridge.toVExpr_lam_telescope
  , ``Lean4LeanBridge.foldApp_eq_vAppN
  , ``Lean4LeanBridge.foldApp_none
  , ``Lean4LeanBridge.toVExpr_fold_app
  , ``Lean4LeanBridge.unfoldApps_acc
  , ``Lean4LeanBridge.toVExpr_spine
  , ``Lean4LeanBridge.lookup_nil
  , ``Lean4LeanBridge.lookup_none_of_forall_ne
  , ``Lean4LeanBridge.lookup_head
  , ``Lean4LeanBridge.lookup_cons_ne
  , ``Lean4LeanBridge.valMatchesTypeExpr_const_nil_iff
  , ``Lean4LeanBridge.valMatchesTypeExpr_u64_eq
  , ``Lean4LeanBridge.valMatchesTypeExpr_u32_eq
  , ``Lean4LeanBridge.valMatchesTypeExpr_bool_eq
  , ``Lean4LeanBridge.isSupportedValueType_const
  , ``Lean4LeanBridge.isSupportedValueType_u64_eq
  , ``Lean4LeanBridge.isSupportedValueType_u32_eq
  , ``Lean4LeanBridge.isSupportedValueType_bool_eq
  , ``Lean4LeanBridge.isSupportedValueType_iff
  , ``Lean4LeanBridge.exprVal_isSupportedType_some
  , ``Lean4LeanBridge.exprVal_cases
  , ``Lean4LeanBridge.exprVal_u64_ne_bool
  , ``Lean4LeanBridge.exprVal_u32_ne_bool
  , ``Lean4LeanBridge.exprVal_u64_ne_u32
  , ``Lean4LeanBridge.vexpr_inst_closedN_eq
  , ``Lean4LeanBridge.vexpr_liftN_zero
  , ``Lean4LeanBridge.vexpr_liftN_liftN
  , ``Lean4LeanBridge.vexpr_inst_lift
  , ``Lean4LeanBridge.vexpr_inst_liftN
  , ``Lean4LeanBridge.vexpr_inst_liftN_plus
  , ``Lean4LeanBridge.vexpr_inst_liftN_bvar
  , ``Lean4LeanBridge.vexpr_instL_instL
  , ``Lean4LeanBridge.vexpr_instL_liftN
  , ``Lean4LeanBridge.vexpr_closedN_liftN
  , ``Lean4LeanBridge.vexpr_closedN_mono
  , ``Lean4LeanBridge.vexpr_closedN_instL
  , ``Lean4LeanBridge.vexpr_closedN_inst
  , ``Lean4LeanBridge.vexpr_closedN_default
  , ``Lean4LeanBridge.vexpr_insts_nil
  , ``Lean4LeanBridge.vexpr_insts_cons
  , ``Lean4LeanBridge.vexpr_insts_append
  , ``Lean4LeanBridge.vexpr_liftN_default
  , ``Lean4LeanBridge.vexpr_inst_default
  , ``Lean4LeanBridge.vexpr_instL_default
  , ``Lean4LeanBridge.vexpr_instL_id
  , ``Lean4LeanBridge.vexpr_levelWF_liftN
  , ``Lean4LeanBridge.vexpr_levelWF_instL
  , ``Lean4LeanBridge.vexpr_closedN_instL_rev
  , ``Lean4LeanBridge.vlevel_eval_zero
  , ``Lean4LeanBridge.vlevel_eval_param
  , ``Lean4LeanBridge.vlevel_eval_succ
  , ``Lean4LeanBridge.vlevel_eval_max
  , ``Lean4LeanBridge.vlevel_eval_imax
  , ``Lean4LeanBridge.vlevel_eval_inst
  , ``Lean4LeanBridge.vlevel_inst_id
  , ``Lean4LeanBridge.vlevel_inst_inst
  , ``Lean4LeanBridge.vlevel_params_length
  , ``Lean4LeanBridge.vlevel_wf_mono
  , ``Lean4LeanBridge.vlevel_wf_inst
  , ``Lean4LeanBridge.vlevel_ofLevel_zero
  , ``Lean4LeanBridge.vlevel_ofLevel_mvar
  , ``Lean4LeanBridge.vlevel_eval_nil_zero
  , ``Lean4LeanBridge.vlevel_eval_nil_succ
  , ``Lean4LeanBridge.toVExpr_u64_ty
  , ``Lean4LeanBridge.toVExpr_u32_ty
  , ``Lean4LeanBridge.toVExpr_bool_ty
  , ``Lean4LeanBridge.vBool_closed
  , ``Lean4LeanBridge.vUInt64_closed
  , ``Lean4LeanBridge.vUInt32_closed
  , ``Lean4LeanBridge.vBool_ne_uInt64
  , ``Lean4LeanBridge.vBool_ne_uInt32
  , ``Lean4LeanBridge.vUInt64_ne_vUInt32
  , ``Lean4LeanBridge.vexpr_inst_const
  , ``Lean4LeanBridge.vexpr_inst_sort
  , ``Lean4LeanBridge.vexpr_liftN_const
  , ``Lean4LeanBridge.vexpr_instL_const
  , ``Lean4LeanBridge.vexpr_inst_app
  , ``Lean4LeanBridge.vexpr_inst_lam
  , ``Lean4LeanBridge.vexpr_inst_forallE
  , ``Lean4LeanBridge.vexpr_liftN_const_zero
  ]

theorem bridgedTheorems_nodup : bridgedTheorems.Nodup := by
  decide

def minAuditedTheorems : Nat := 50

theorem bridgedTheorems_length_ge : bridgedTheorems.length >= minAuditedTheorems := by
  decide

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

elab "#verify_lean4lean_bridge_axioms" : command => do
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
  logInfo m!"[lean4lean-bridge] Verified {bridgedTheorems.length} translation agreement theorems (zero non-standard axioms)"

#verify_lean4lean_bridge_axioms

end Lean4LeanBridge.Audit
