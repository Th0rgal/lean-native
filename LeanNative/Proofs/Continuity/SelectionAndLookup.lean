import LeanNative.Driver.BuildExe

/-!
# Production Hybrid Selection & First-Match Lookup Continuity

Connects `BuildExe.classifyFromIngested` (`.hybrid`, `.x86_64`) and `BuildExe.closeNativeCone`
to `Transform.optimizeModule`:

1. `cone_sublist` / `hybrid_sublist`: `closeNativeCone` discards whole declarations only,
   preserving bodies, parameter lists, borrow flags, return types, recursion flags, and relative order.
2. `retained_lookup` / `guarded_lookup`: under `Nodup` of optimized declaration names, any retained
   declaration resolves identically under first-match `Module.findDecl?` in both `selected` and
   `(optimizeModule raw).1`.
3. `reachable_refused` + two-sided counterexamples:
   - `duplicate_drop_changes_lookup`: without `Nodup`, dropping the first of two same-named
     declarations changes `findDecl?` resolution.
   - `extern_only_helper_refused`: a dropped helper surviving only in `externSigs` is rejected by
     `reachableGuard`.
-/

namespace LeanNative.Proofs.Continuity

open LeanNative.IR LeanNative.Driver.BuildExe LeanNative.Transform

/-- `closeNativeCone` returns an ordered sublist of the input declarations for every fuel and check. -/
theorem cone_sublist (arch : TargetArch) (sigs : List (String × List LNIRType × LNIRType))
    (ok : LNIR0.Module → Bool) (fuel : Nat) (ds : List LNIR0.Decl)
    (fb : List (String × String)) :
    List.Sublist (closeNativeCone arch sigs ok fuel ds fb).1 ds := by
  induction fuel generalizing ds fb with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    simp only [closeNativeCone, List.partition_eq_filter_filter]
    split
    · split
      · refine (ih _ _).trans ?_
        exact List.filter_sublist.trans List.filter_sublist
      · split
        · exact List.filter_sublist
        · split
          · exact List.nil_sublist _
          · refine (ih _ _).trans ?_
            exact List.filter_sublist.trans List.filter_sublist
    · exact (ih _ _).trans List.filter_sublist

/-- `BuildExe`'s hybrid cone keeps an ordered subsequence of `(optimizeModule raw).1.decls`. -/
theorem hybrid_sublist (arch : TargetArch) (raw : LNIR0.Module) (fb : List (String × String)) :
    let m := optimizeModuleCore raw
    List.Sublist (closeNativeCone arch m.externSigs
      (fun c => (LeanNative.Backend.LLVMLower.lowerModuleChecked c arch).isSome)
      (m.decls.length + 1) m.decls fb).1 (optimizeModule raw).1.decls := by
  dsimp only
  rw [← optimizeModuleCore_eq]
  exact cone_sublist _ _ _ _ _ _

/-- Pure `closedMod` constructed by the `.hybrid` branch of `BuildExe.classifyFromIngested`. -/
def selected (filePath : String) (raw : LNIR0.Module) (fb : List (String × String))
    (arch : TargetArch := .x86_64) : LNIR0.Module :=
  let m := optimizeModuleCore raw
  let closed := closeNativeCone arch m.externSigs
    (fun c => (LeanNative.Backend.LLVMLower.lowerModuleChecked c arch).isSome)
    (m.decls.length + 1) m.decls fb
  { moduleName := filePath
    decls := closed.1
    externSigs := m.externSigs
    constReads := raw.constReads }

theorem selected_fields (filePath : String) (raw : LNIR0.Module) (fb : List (String × String))
    (arch : TargetArch) :
    (selected filePath raw fb arch).moduleName = filePath ∧
    (selected filePath raw fb arch).externSigs = (optimizeModule raw).1.externSigs ∧
    (selected filePath raw fb arch).constReads = raw.constReads := by
  refine ⟨rfl, ?_, rfl⟩
  show (optimizeModuleCore raw).externSigs = (optimizeModule raw).1.externSigs
  exact congrArg LNIR0.Module.externSigs (optimizeModuleCore_eq raw)

theorem selected_sublist (filePath : String) (raw : LNIR0.Module) (fb : List (String × String))
    (arch : TargetArch) :
    (selected filePath raw fb arch).decls.Sublist (optimizeModule raw).1.decls :=
  hybrid_sublist arch raw fb

theorem find_unique_decl (ds : List LNIR0.Decl) (d : LNIR0.Decl)
    (unique : (ds.map LNIR0.Decl.name).Nodup) (mem : d ∈ ds) :
    ds.find? (fun x => x.name == d.name) = some d := by
  induction ds with
  | nil => simp at mem
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | tail
    · simp
    · have ne : x.name ≠ d.name := by
        intro eq
        apply unique.1
        rw [eq]
        exact List.mem_map_of_mem tail
      rw [List.find?_cons, beq_eq_false_iff_ne.mpr ne]
      exact ih unique.2 tail

/-- A retained declaration wins first-match `findDecl?` in both `selected` and `optimizeModule`. -/
theorem retained_lookup (filePath : String) (raw : LNIR0.Module) (fb : List (String × String))
    (arch : TargetArch)
    (unique : ((optimizeModule raw).1.decls.map LNIR0.Decl.name).Nodup)
    (d : LNIR0.Decl) (mem : d ∈ (selected filePath raw fb arch).decls) :
    (selected filePath raw fb arch).findDecl? d.name = some d ∧
    (optimizeModule raw).1.findDecl? d.name = some d := by
  have sub := selected_sublist filePath raw fb arch
  exact ⟨find_unique_decl _ d ((sub.map LNIR0.Decl.name).nodup unique) mem,
    find_unique_decl _ d unique (sub.subset mem)⟩

theorem selected_nodup (filePath : String) (raw : LNIR0.Module) (fb : List (String × String))
    (arch : TargetArch)
    (unique : ((optimizeModule raw).1.decls.map LNIR0.Decl.name).Nodup) :
    ((selected filePath raw fb arch).decls.map LNIR0.Decl.name).Nodup :=
  ((selected_sublist filePath raw fb arch).map LNIR0.Decl.name).nodup unique

theorem lookup_of_hit (filePath : String) (raw : LNIR0.Module) (fb : List (String × String))
    (arch : TargetArch)
    (unique : ((optimizeModule raw).1.decls.map LNIR0.Decl.name).Nodup)
    (name : String) (d : LNIR0.Decl)
    (hit : (selected filePath raw fb arch).findDecl? name = some d) :
    (optimizeModule raw).1.findDecl? name = some d := by
  unfold LNIR0.Module.findDecl? at hit
  have hn : d.name = name := by simpa using List.find?_some hit
  exact hn ▸ (retained_lookup filePath raw fb arch unique d (List.mem_of_find?_eq_some hit)).2

/-- Decidable check that every name in `names` is retained as a native declaration in `m`
    (ignoring `externSigs`). -/
def nativeGuard (m : LNIR0.Module) (names : List String) : Bool :=
  names.all fun n => (m.findDecl? n).isSome

/-- Decidable production selection gate: optimized declaration names are unique and every required
    name in `names` is natively retained in `selected`. -/
def reachableGuard (filePath : String) (raw : LNIR0.Module) (fb : List (String × String))
    (names : List String) (arch : TargetArch := .x86_64) : Bool :=
  decide ((optimizeModuleCore raw).decls.map LNIR0.Decl.name).Nodup &&
    nativeGuard (selected filePath raw fb arch) names

theorem guarded_lookup (filePath : String) (raw : LNIR0.Module) (fb : List (String × String))
    (names : List String) (arch : TargetArch)
    (ok : reachableGuard filePath raw fb names arch = true)
    (name : String) (mem : name ∈ names) :
    ∃ d, (selected filePath raw fb arch).findDecl? name = some d ∧
      (optimizeModule raw).1.findDecl? name = some d := by
  simp only [reachableGuard, optimizeModuleCore_eq, Bool.and_eq_true, decide_eq_true_eq,
    nativeGuard, List.all_eq_true] at ok
  have present := ok.2 name mem
  cases h : (selected filePath raw fb arch).findDecl? name with
  | none => simp [h] at present
  | some d => exact ⟨d, rfl, lookup_of_hit filePath raw fb arch ok.1 name d h⟩

theorem guarded_nodup (filePath : String) (raw : LNIR0.Module) (fb : List (String × String))
    (names : List String) (arch : TargetArch)
    (ok : reachableGuard filePath raw fb names arch = true) :
    ((optimizeModule raw).1.decls.map LNIR0.Decl.name).Nodup ∧
    ((selected filePath raw fb arch).decls.map LNIR0.Decl.name).Nodup := by
  simp only [reachableGuard, optimizeModuleCore_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1, selected_nodup filePath raw fb arch ok.1⟩

theorem missing_refused (m : LNIR0.Module) (names : List String) (name : String)
    (mem : name ∈ names) (absent : m.findDecl? name = none) :
    nativeGuard m names = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  unfold nativeGuard at ok
  have present := List.all_eq_true.mp ok name mem
  simp [absent] at present

theorem reachable_refused (filePath : String) (raw : LNIR0.Module) (fb : List (String × String))
    (names : List String) (arch : TargetArch) (name : String) (mem : name ∈ names)
    (absent : (selected filePath raw fb arch).findDecl? name = none) :
    reachableGuard filePath raw fb names arch = false := by
  unfold reachableGuard
  rw [missing_refused _ names name mem absent, Bool.and_false]

/-! ## Two-sided controls: duplicate-name counterexample & `externSigs`-only helper refusal -/

private def dupBadFirst : LNIR0.Decl :=
  { name := "dupFn"
    params := [{ id := 0, name := "x", ty := .scalar .i64 }]
    retTy := .scalar .i64
    body := .call 1 (.scalar .i64) "unresolved_missing_callee" [0] (.ret 1) }

private def dupGoodSecond : LNIR0.Decl :=
  { name := "dupFn"
    params := [{ id := 0, name := "x", ty := .scalar .i64 }]
    retTy := .scalar .i64
    body := .ret 0 }

private def dupRawMod : LNIR0.Module :=
  { moduleName := "dup_cex", decls := [dupBadFirst, dupGoodSecond] }

/-- Without `Nodup`, an ordered sublist `[dupGoodSecond]` of `[dupBadFirst, dupGoodSecond]`
    changes `findDecl? "dupFn"` from `dupBadFirst` to `dupGoodSecond`; `reachableGuard` rejects
    duplicate optimized names (`= false`) before checking presence. -/
theorem duplicate_drop_changes_lookup :
    List.Sublist [dupGoodSecond] dupRawMod.decls ∧
    dupRawMod.findDecl? "dupFn" = some dupBadFirst ∧
    ({ moduleName := "dup_cex", decls := [dupGoodSecond] } : LNIR0.Module).findDecl? "dupFn" =
      some dupGoodSecond ∧
    dupBadFirst ≠ dupGoodSecond ∧
    reachableGuard "dup_cex" dupRawMod [] ["dupFn"] .x86_64 = false := by
  refine ⟨List.Sublist.cons _ (List.Sublist.refl _), rfl, rfl, ?_, rfl⟩
  intro h
  have bad := congrArg LNIR0.Decl.body h
  cases bad

private def extCaller : LNIR0.Decl :=
  { name := "outer"
    params := [{ id := 0, name := "x", ty := .scalar .i64 }]
    retTy := .scalar .i64
    body := .call 1 (.scalar .i64) "helper" [0] (.ret 1) }

private def extHelper : LNIR0.Decl :=
  { extCaller with name := "helper", body := .ret 0 }

private def externOnlyMod : LNIR0.Module :=
  { moduleName := "mixed"
    decls := [extCaller]
    externSigs := [("helper", [.scalar .i64], .scalar .i64)] }

/-- Even when `"helper"` is present in `externSigs` (so `closeNativeCone` keeps `"outer"`),
    `nativeGuard` rejects `["outer", "helper"]` unless `"helper"` has an actual native body. -/
theorem extern_only_helper_refused :
    externOnlyMod.externSigs.any (fun s => s.1 == "helper") = true ∧
    nativeGuard externOnlyMod ["outer", "helper"] = false ∧
    nativeGuard { externOnlyMod with decls := [extCaller, extHelper] } ["outer", "helper"] = true :=
  ⟨rfl, rfl, rfl⟩

end LeanNative.Proofs.Continuity
