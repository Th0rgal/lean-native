import LeanNative.Backend.ExtAttrs

/-!
# Target Extension-Attribute & Emitted-Text Continuity (`AttrContinuity`)

Connects `ExtAttrs.emitModuleLLVMExtAttr?` (the exact production emitter invoked by
`Driver.BuildExe.buildExecutableFromClassified`) back to `LLVMLower.lowerModuleChecked`,
`LLVMAst.parseModule`, and `LLVMAst.execFn`:

1. `continuity`: if `emitModuleLLVMExtAttr? src arch = some text`, then `arch ≠ .hostUnknown`,
   `lowerModuleChecked src arch = some checked`, `parseModule text = some (annotateExtAttrs arch checked)`,
   and for every function `f`, arguments `args`, `fuel`, and `oracle`,
   `execFn (annotateExtAttrs arch checked) (annotated arch f) args fuel oracle = execFn checked f args fuel oracle`.
2. `callSiteExtAttrSafe`: explicit decidable check detecting narrow (`i1`/`i8`/`i16`) call-site
   parameters or returns on extending targets (where `PP.ppInstr` currently omits `zeroext` on
   `call` instructions, an ABI/LLVM-LangRef boundary invisible to `execFn`).
3. Two-sided controls: narrow `i8` functions mutate AST under `annotateExtAttrs .x86_64`, preserve
   modeled `execFn`, and are flagged (`= false`) by `callSiteExtAttrSafe .x86_64` at call sites,
   whereas wide (`i32`/`i64`/`ptr`) modules satisfy `callSiteExtAttrSafe = true` and `annotateExtAttrs = id`.
-/

namespace LeanNative.Proofs.Continuity

open LeanNative.IR
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower
open LeanNative.Backend.ExtAttrs

/-- Parameter annotation performed by `annotateExtAttrs` when `extendsNarrowArgs arch = true`. -/
def annotParam (arch : TargetArch) (p : LLVMParam) : LLVMParam :=
  if !extendsNarrowArgs arch then p
  else if p.attrs.isEmpty then { p with attrs := (PP.extAttrOfTy p.ty).toList } else p

/-- Function annotation performed by `annotateExtAttrs`. -/
def annotated (arch : TargetArch) (f : LLVMFn) : LLVMFn :=
  if !extendsNarrowArgs arch then f
  else
    { f with
      retExtAttr := f.retExtAttr <|> PP.extAttrOfTy f.retTy
      params := f.params.map (annotParam arch) }

theorem functions_eq (arch : TargetArch) (m : LLVMModule) :
    (annotateExtAttrs arch m).fns = m.fns.map (annotated arch) := by
  unfold annotateExtAttrs annotated
  cases h : extendsNarrowArgs arch <;> simp [annotParam, h]

theorem globals_eq (arch : TargetArch) (m : LLVMModule) :
    initGlobals (annotateExtAttrs arch m) = initGlobals m := by
  unfold annotateExtAttrs
  cases extendsNarrowArgs arch <;> rfl

theorem annotated_name (arch : TargetArch) (f : LLVMFn) : (annotated arch f).name = f.name := by
  unfold annotated; split <;> rfl

theorem annotated_cc (arch : TargetArch) (f : LLVMFn) : (annotated arch f).cc = f.cc := by
  unfold annotated; split <;> rfl

theorem annotated_blocks (arch : TargetArch) (f : LLVMFn) : (annotated arch f).blocks = f.blocks := by
  unfold annotated; split <;> rfl

private theorem annotParam_name (arch : TargetArch) (p : LLVMParam) :
    (annotParam arch p).name = p.name := by
  unfold annotParam
  split
  · rfl
  · split <;> rfl

private theorem bind_map_annot (arch : TargetArch) (ps : List LLVMParam) (vs : List LLVMVal)
    (st : ExecState) :
    bindArgs st (ps.map (annotParam arch)) vs = bindArgs st ps vs := by
  induction ps generalizing vs st with
  | nil => rfl
  | cons p ps ih =>
    cases vs with
    | nil => rfl
    | cons v vs => simp only [List.map_cons, bindArgs, annotParam_name, ih]

theorem binding_eq (arch : TargetArch) (f : LLVMFn) (vs : List LLVMVal) (st : ExecState) :
    bindArgs st (annotated arch f).params vs = bindArgs st f.params vs := by
  unfold annotated
  split
  · rfl
  · exact bind_map_annot arch f.params vs st

private theorem find_map_annot (arch : TargetArch) (fs : List LLVMFn) (sym : GlobalSym) :
    (fs.map (annotated arch)).find? (fun f => f.name == sym) =
      (fs.find? (fun f => f.name == sym)).map (annotated arch) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.find?_cons, annotated_name]
    cases (f.name == sym) with
    | true => rfl
    | false => exact ih

theorem lookup_annot (arch : TargetArch) (m : LLVMModule) (sym : GlobalSym) :
    (annotateExtAttrs arch m).fns.find? (fun f => f.name == sym) =
      (m.fns.find? (fun f => f.name == sym)).map (annotated arch) := by
  rw [functions_eq]
  exact find_map_annot arch m.fns sym

theorem blocks_exec_eq (arch : TargetArch)
    (call : ExecState → Option RegName → CallingConv → LLVMType → GlobalSym →
      List LLVMVal → ExecOutcome ⊕ ExecState)
    (f : LLVMFn) (fuel : Nat) (st : ExecState) (b : LLVMBlock) :
    execBlockBy call (annotated arch f) fuel st b = execBlockBy call f fuel st b := by
  induction fuel generalizing st b with
  | zero => rfl
  | succ k ih =>
    simp only [execBlockBy, findBlock, annotated_blocks, ih]

theorem calls_exec_eq (arch : TargetArch) (m : LLVMModule) (fuel : Nat)
    (oracle : GlobalSym → List LLVMVal → ByteMem → Option ExtResult)
    (st : ExecState) (dst : Option RegName) (cc : CallingConv) (ty : LLVMType)
    (sym : GlobalSym) (args : List LLVMVal) :
    runCallWith (annotateExtAttrs arch m) fuel st dst cc ty sym args oracle =
    runCallWith m fuel st dst cc ty sym args oracle := by
  induction fuel generalizing st dst cc ty sym args with
  | zero => rfl
  | succ k ih =>
    have handlers :
        (fun s d c r g a => runCallWith (annotateExtAttrs arch m) k s d c r g a oracle) =
        (fun s d c r g a => runCallWith m k s d c r g a oracle) := by
      funext s d c r g a
      exact ih s d c r g a
    by_cases ht : sym == "llvm.trap"
    · simp only [runCallWith, ht, ↓reduceIte]
    cases hi : intrinsicResult sym args with
    | some v => simp only [runCallWith, ht, Bool.false_eq_true, ↓reduceIte, hi]
    | none =>
      cases hf : m.fns.find? (fun f => f.name == sym) with
      | none =>
        simp only [runCallWith, ht, Bool.false_eq_true, ↓reduceIte, hi, lookup_annot, hf,
          Option.map_none]
      | some f =>
        simp only [runCallWith, ht, Bool.false_eq_true, ↓reduceIte, hi, lookup_annot, hf,
          Option.map_some, annotated_cc, annotated_blocks, binding_eq, blocks_exec_eq]
        rw [handlers]

theorem execution_eq (arch : TargetArch) (m : LLVMModule) (f : LLVMFn) (args : List LLVMVal)
    (fuel : Nat) (oracle : GlobalSym → List LLVMVal → ByteMem → Option ExtResult) :
    execFn (annotateExtAttrs arch m) (annotated arch f) args fuel oracle =
    execFn m f args fuel oracle := by
  have handlers :
      (fun s d c r g a => runCallWith (annotateExtAttrs arch m) fuel s d c r g a oracle) =
      (fun s d c r g a => runCallWith m fuel s d c r g a oracle) := by
    funext s d c r g a
    exact calls_exec_eq arch m fuel oracle s d c r g a
  simp only [execFn, globals_eq, annotated_blocks, binding_eq, execBlock, blocks_exec_eq]
  rw [handlers]

private theorem roundtrip_verified {candidate checked : LLVMModule}
    (h : verifyModuleRoundtrip candidate = some checked) :
    checked = candidate ∧ parseModule (PP.ppModule candidate) = some candidate := by
  unfold verifyModuleRoundtrip at h
  split at h
  · next parsed hp =>
    split at h
    · next he =>
      exact ⟨(Option.some.inj h).symm, hp.trans (congrArg some (eq_of_beq he))⟩
    · contradiction
  · contradiction

/-- Production emission continuity: `emitModuleLLVMExtAttr? src arch = some text` guarantees
    `arch ≠ .hostUnknown`, `lowerModuleChecked src arch = some checked`, exact parse recovery
    `parseModule text = some (annotateExtAttrs arch checked)`, and `execFn` equivalence across
    all functions, fuels, and external oracles. -/
theorem emitExtAttr_continuity (src : LNIR0.Module) (arch : TargetArch) (text : String)
    (emitted : emitModuleLLVMExtAttr? src arch = some text) :
    arch ≠ .hostUnknown ∧
    ∃ checked, lowerModuleChecked src arch = some checked ∧
      parseModule text = some (annotateExtAttrs arch checked) ∧
      (annotateExtAttrs arch checked).fns = checked.fns.map (annotated arch) ∧
      ∀ f args fuel oracle,
        execFn (annotateExtAttrs arch checked) (annotated arch f) args fuel oracle =
        execFn checked f args fuel oracle := by
  cases arch with
  | hostUnknown => simp [emitModuleLLVMExtAttr?] at emitted
  | x86_64 | arm64 | riscv64 | macosArm64 | macosX86_64 =>
    refine ⟨by decide, ?_⟩
    simp only [emitModuleLLVMExtAttr?] at emitted
    cases hl : lowerModuleChecked src _ with
    | none => simp [hl] at emitted
    | some checked =>
      rw [hl] at emitted
      simp only [Option.bind, Option.map_eq_some_iff] at emitted
      obtain ⟨out, hv, ht⟩ := emitted
      obtain ⟨hout, hp⟩ := roundtrip_verified hv
      rw [hout] at ht
      rw [← ht]
      exact ⟨checked, rfl, hp, functions_eq _ checked, execution_eq _ checked⟩

/-! ## Call-Site Narrow-Integer Extension ABI Guard (`callSiteExtAttrSafe`) -/

/-- Whether an instruction avoids unannotated narrow (`i1`/`i8`/`i16`) call-site arguments or
    return values (`PP.ppInstr` prints `call` without `zeroext`/`signext`). -/
def instrCallExtAttrSafe : LLVMInstr → Bool
  | .call _ retTy callee args _ =>
    if ['l', 'l', 'v', 'm', '.'].isPrefixOf callee.toList then true
    else (PP.extAttrOfTy retTy).isNone && args.all (fun (ty, _) => (PP.extAttrOfTy ty).isNone)
  | _ => true

/-- Decidable check that `m` has zero unannotated narrow-integer call sites on extending targets. -/
def callSiteExtAttrSafe (arch : TargetArch) (m : LLVMModule) : Bool :=
  if !extendsNarrowArgs arch then true
  else m.fns.all fun fn => fn.blocks.all fun blk => blk.body.all instrCallExtAttrSafe

/-! ## Two-sided controls: narrow `i8` AST mutation & call-site ABI flag vs wide `i64` safety -/

private def narrowFn : LLVMFn :=
  { name := "byteid", retTy := .int .i8
    params := [{ name := "v", ty := .int .i8 }]
    blocks := [{ label := "entry", term := .ret (some (.int .i8, .reg "v")) }] }

private def narrowCaller : LLVMFn :=
  { name := "bytecaller", retTy := .int .i8
    params := [{ name := "v", ty := .int .i8 }]
    blocks := [{ label := "entry"
                 body := [.call (some "r") (.int .i8) "byteid" [(.int .i8, .reg "v")]]
                 term := .ret (some (.int .i8, .reg "r")) }] }

private def narrowMod : LLVMModule := { fns := [narrowFn, narrowCaller] }

private def wideFn : LLVMFn :=
  { name := "wordcaller", retTy := .int .i64
    params := [{ name := "v", ty := .int .i64 }]
    blocks := [{ label := "entry"
                 body := [.call (some "r") (.int .i64) "wordid" [(.int .i64, .reg "v")]]
                 term := .ret (some (.int .i64, .reg "r")) }] }

private def wideMod : LLVMModule := { fns := [wideFn] }

/-- `annotateExtAttrs .x86_64` genuinely mutates `narrowMod`, preserves `execFn`, and
    `callSiteExtAttrSafe .x86_64` rejects the unannotated `i8` call site while accepting `i64`. -/
theorem attr_controls :
    annotateExtAttrs .x86_64 narrowMod ≠ narrowMod ∧
    execFn (annotateExtAttrs .x86_64 narrowMod) (annotated .x86_64 narrowCaller) [.bits .i8 239#8] 2 =
      .returned (some (.bits .i8 239#8)) ∧
    callSiteExtAttrSafe .x86_64 narrowMod = false ∧
    callSiteExtAttrSafe .x86_64 wideMod = true ∧
    annotateExtAttrs .x86_64 wideMod = wideMod := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro h
  have bad := congrArg (fun m : LLVMModule => m.fns.map LLVMFn.retExtAttr) h
  exact (by decide : [some ParamAttr.zeroext, some ParamAttr.zeroext] ≠ [none, none]) bad

end LeanNative.Proofs.Continuity
