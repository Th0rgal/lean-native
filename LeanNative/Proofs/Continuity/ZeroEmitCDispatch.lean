import LeanNative.Driver.BackendMode
import LeanNative.Driver.BuildExe

/-!
# Zero-`EmitC` `--backend=lnir` dispatch closure (`ZeroEmitCDispatch`)

Pure-kernel contracts for the Wave T4c zero-`EmitC` `--backend=lnir` dispatch:

1. `lnir_zero_emitc_dispatch_closed`: whenever `planBackendDispatch .lnir` succeeds on a non-empty
   declaration summary list in which every `compiledNative` declaration is proved, the returned
   receipt is the `.lnir` receipt with `fallbackDecls = []`, `unexplainedFallbacks = []`,
   `fullyProvedClosure = true`, and every declaration compiled natively and recorded in
   `compiledDecls`. Together with `classifyFromIngested` (which fails closed on `initFallbacks`,
   `isInitOrClosedSym` declarations, non-empty `constReads`, and unlowerable `_lean_main`), this
   certifies that a succeeding `--backend=lnir` dispatch links zero `EmitC` stock objects.
2. `lnir_rejects_any_fallback`: any `compiledNative = false` declaration causes
   `planBackendDispatch .lnir` to fail closed (`.isOk = false`).
-/

namespace LeanNative.Proofs.Continuity

open LeanNative.Driver

theorem lnir_zero_emitc_dispatch_closed :
    ∀ (modName : String) (decls : List BackendDeclSummary) (ltoMode : String) (recp : BackendReceipt),
      decls ≠ [] →
      (∀ d ∈ decls, d.compiledNative = true → d.proved = true) →
      planBackendDispatch .lnir modName decls ltoMode = .ok recp →
      recp.mode = .lnir ∧
      recp.fallbackDecls = [] ∧
      recp.unexplainedFallbacks = [] ∧
      recp.fullyProvedClosure = true ∧
      ∀ d ∈ decls, d.compiledNative = true ∧ d.name ∈ recp.compiledDecls := by
  intro modName decls ltoMode recp hne hproved hok
  have hLtoFalse : (ltoMode != "off" && ltoMode != "thin") = false := by
    unfold planBackendDispatch at hok
    split at hok
    · simp at hok
    · rename_i h; simpa using h
  have hNoFb : decls.filter (!·.compiledNative) = [] := by
    unfold planBackendDispatch at hok
    generalize hgen : decls.filter (!·.compiledNative) = fbs at hok ⊢
    cases fbs with
    | nil => rfl
    | cons fb rest => simp [hLtoFalse] at hok
  have hAll : ∀ d ∈ decls, d.compiledNative = true := by
    intro d hd
    cases hcb : d.compiledNative with
    | true => rfl
    | false =>
      exfalso
      have hmem : d ∈ decls.filter (!·.compiledNative) := by
        apply List.mem_filter.mpr
        refine ⟨hd, ?_⟩
        show (!d.compiledNative) = true
        simp [hcb]
      rw [hNoFb] at hmem
      simp at hmem
  have hSelf : decls.filter (fun d => d.compiledNative) = decls := List.filter_eq_self.mpr hAll
  have hProvedAll : ∀ d ∈ decls, d.proved = true := fun d hd => hproved d hd (hAll d hd)
  have hProvedSelf : decls.filter (fun d => d.proved) = decls := List.filter_eq_self.mpr hProvedAll
  unfold planBackendDispatch at hok
  simp [hLtoFalse, hNoFb] at hok
  -- `mkReceipt` is private to `BackendMode`; extract the receipt through definitional unfolding.
  have hinj := Except.ok.inj hok
  have hrc : recp = { mode := .lnir, moduleName := modName, ltoMode := ltoMode,
                      provedDecls := decls.map (fun d => d.name),
                      compiledDecls := decls.map (fun d => d.name),
                      fallbackDecls := [],
                      fullyProvedClosure := true } := by
    rw [← hinj]
    simp [BackendReceipt.withPolicy, hSelf, hProvedSelf, hne]
  subst hrc
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro d hd
  exact ⟨hAll d hd, List.mem_map.mpr ⟨d, hd, rfl⟩⟩

theorem lnir_rejects_any_fallback :
    ∀ (modName : String) (decls : List BackendDeclSummary) (ltoMode : String),
      (∃ d ∈ decls, d.compiledNative = false) →
      (planBackendDispatch .lnir modName decls ltoMode).isOk = false := by
  intro modName decls ltoMode ⟨d, hd, hcb⟩
  have hb' : (!d.compiledNative) = true := by simp [hcb]
  have hmemFb : d ∈ decls.filter (!·.compiledNative) := by
    apply List.mem_filter.mpr
    exact ⟨hd, hb'⟩
  have hfbNe : decls.filter (!·.compiledNative) ≠ [] := by
    intro hnil
    rw [hnil] at hmemFb
    simp at hmemFb
  obtain ⟨fb, rest, hcons⟩ := List.exists_cons_of_ne_nil hfbNe
  unfold planBackendDispatch
  split
  · rfl
  · simp [hcons] <;> rfl

end LeanNative.Proofs.Continuity
