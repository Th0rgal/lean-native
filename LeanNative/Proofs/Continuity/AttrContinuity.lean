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
2. `callSiteExtAttrSafe`: explicit decidable check detecting call sites whose narrow
   (`i1`/`i8`/`i16`) return or argument types still lack the extension attribute the target ABI
   requires (an ABI/LLVM-LangRef boundary invisible to `execFn`).
3. `callSiteExtAttrSafe_annotateExtAttrs`: `annotateExtAttrs` closes every such gap, for every
   target and every module.
4. Two-sided controls: narrow `i8` functions mutate AST under `annotateExtAttrs .x86_64`, preserve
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

/-- Block annotation performed by `annotateExtAttrs` (`annotateBlock` on extending targets). -/
def annotBlockOf (arch : TargetArch) (b : LLVMBlock) : LLVMBlock :=
  if !extendsNarrowArgs arch then b else annotateBlock b

/-- Function annotation performed by `annotateExtAttrs`. -/
def annotated (arch : TargetArch) (f : LLVMFn) : LLVMFn :=
  if !extendsNarrowArgs arch then f
  else
    { f with
      retExtAttr := f.retExtAttr <|> PP.extAttrOfTy f.retTy
      params := f.params.map (annotParam arch)
      blocks := f.blocks.map annotateBlock }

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

theorem annotated_blocks (arch : TargetArch) (f : LLVMFn) :
    (annotated arch f).blocks = f.blocks.map (annotBlockOf arch) := by
  unfold annotated annotBlockOf
  split
  · simp
  · rfl

theorem annotateBlock_label (b : LLVMBlock) : (annotateBlock b).label = b.label := rfl

theorem annotateBlock_phis (b : LLVMBlock) : (annotateBlock b).phis = b.phis := rfl

theorem annotateBlock_body (b : LLVMBlock) :
    (annotateBlock b).body = b.body.map annotateCallInstr := rfl

theorem annotateBlock_term (b : LLVMBlock) : (annotateBlock b).term = b.term := rfl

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

private theorem find_map_annotBlock (bs : List LLVMBlock) (lbl : BlockLabel) :
    (bs.map annotateBlock).find? (fun b => b.label == lbl) =
      (bs.find? (fun b => b.label == lbl)).map annotateBlock := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.find?_cons, annotateBlock_label]
    cases (b.label == lbl) with
    | true => rfl
    | false => exact ih

private theorem findBlock_annot (fn fn' : LLVMFn) (hb : fn'.blocks = fn.blocks.map annotateBlock)
    (lbl : BlockLabel) : findBlock fn' lbl = (findBlock fn lbl).map annotateBlock := by
  unfold findBlock
  rw [hb, find_map_annotBlock]

private theorem branch_annot
    (call : ExecState → Option RegName → CallingConv → LLVMType → GlobalSym →
      List LLVMVal → ExecOutcome ⊕ ExecState)
    (fn fn' : LLVMFn) (hb : fn'.blocks = fn.blocks.map annotateBlock)
    (lbl : BlockLabel) (st : ExecState) (k : Nat) (msg : String)
    (ih : ∀ next, execBlockBy call fn' k st (annotateBlock next) = execBlockBy call fn k st next) :
    (match findBlock fn' lbl with
     | none => CalleeRes.ub msg
     | some next => execBlockBy call fn' k st next) =
    (match findBlock fn lbl with
     | none => CalleeRes.ub msg
     | some next => execBlockBy call fn k st next) := by
  rw [findBlock_annot fn fn' hb lbl]
  cases hF : findBlock fn lbl with
  | none => rfl
  | some next => exact ih next

private theorem stepInstrBy_annot
    (call : ExecState → Option RegName → CallingConv → LLVMType → GlobalSym →
      List LLVMVal → ExecOutcome ⊕ ExecState) :
    ∀ (st : ExecState) (ins : LLVMInstr),
      stepInstrBy call st (annotateCallInstr ins) = stepInstrBy call st ins := by
  intro st ins
  cases ins <;> simp only [annotateCallInstr]
  all_goals first | rfl | (split <;> rfl)

private theorem execInstrsBy_annot
    (call : ExecState → Option RegName → CallingConv → LLVMType → GlobalSym →
      List LLVMVal → ExecOutcome ⊕ ExecState) :
    ∀ (st : ExecState) (is : List LLVMInstr),
      execInstrsBy call st (is.map annotateCallInstr) = execInstrsBy call st is
  | st, [] => rfl
  | st, ins :: rest => by
      simp only [List.map_cons, execInstrsBy, stepInstrBy_annot]
      cases stepInstrBy call st ins with
      | inl _ => rfl
      | inr st' => exact execInstrsBy_annot call st' rest

theorem execBlockBy_annot
    (call : ExecState → Option RegName → CallingConv → LLVMType → GlobalSym →
      List LLVMVal → ExecOutcome ⊕ ExecState)
    (fn fn' : LLVMFn) (hb : fn'.blocks = fn.blocks.map annotateBlock) :
    ∀ (fuel : Nat) (st : ExecState) (b : LLVMBlock),
      execBlockBy call fn' fuel st (annotateBlock b) = execBlockBy call fn fuel st b
  | 0, _, _ => rfl
  | k + 1, st, b => by
    have hIns : execInstrsBy call (commitPhis st (evalPhis st st.prevBlock b.phis))
        (b.body.map annotateCallInstr) =
        execInstrsBy call (commitPhis st (evalPhis st st.prevBlock b.phis)) b.body :=
      execInstrsBy_annot call _ b.body
    rw [execBlockBy, execBlockBy, annotateBlock_phis, annotateBlock_body, annotateBlock_term,
      annotateBlock_label]
    dsimp only
    rw [hIns]
    cases execInstrsBy call (commitPhis st (evalPhis st st.prevBlock b.phis)) b.body with
    | inl out => cases out <;> rfl
    | inr st' =>
      dsimp only
      cases b.term with
      | ret r => cases r <;> rfl
      | unreachable => rfl
      | br lbl =>
        dsimp only
        exact branch_annot call fn fn' hb lbl _ k _
          (fun next => execBlockBy_annot call fn fn' hb k _ next)
      | condBr condOp tLbl eLbl =>
        dsimp only
        split
        · rfl
        · exact branch_annot call fn fn' hb _ _ k _
            (fun next => execBlockBy_annot call fn fn' hb k _ next)
        · rfl
      | switch w scrutOp defLbl cases =>
        dsimp only
        split
        · rfl
        · split
          · exact branch_annot call fn fn' hb _ _ k _
              (fun next => execBlockBy_annot call fn fn' hb k _ next)
          · rfl
        · rfl

theorem blocks_exec_eq (arch : TargetArch)
    (call : ExecState → Option RegName → CallingConv → LLVMType → GlobalSym →
      List LLVMVal → ExecOutcome ⊕ ExecState)
    (f : LLVMFn) (fuel : Nat) (st : ExecState) (b : LLVMBlock) :
    execBlockBy call (annotated arch f) fuel st (annotBlockOf arch b) = execBlockBy call f fuel st b := by
  unfold annotated annotBlockOf
  split
  · rfl
  · exact execBlockBy_annot call f _ rfl fuel st b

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
          Option.map_some, annotated_cc, annotated_blocks, binding_eq]
        generalize hB : f.blocks = bs
        cases bs with
        | nil => rfl
        | cons entry rest =>
          simp only [List.map_cons, blocks_exec_eq]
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
  simp only [execFn, globals_eq, annotated_blocks, binding_eq]
  generalize hB : f.blocks = bs
  cases bs with
  | nil => rfl
  | cons entry rest =>
    simp only [List.map_cons, execBlock, blocks_exec_eq]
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

/-- Whether a call-site extension attribute is ABI-valid for `ty`: narrow integer types
    (`(PP.extAttrOfTy ty).isSome`) require an explicit `zeroext` or `signext`, while wide types
    must carry `none`. -/
def extAttrOK (ty : LLVMType) (a : Option ParamAttr) : Bool :=
  if (PP.extAttrOfTy ty).isSome then
    match a with
    | some .zeroext | some .signext => true
    | _ => false
  else
    a.isNone

/-- Whether every call argument already carries the extension attribute its type requires. -/
def argAttrsSafe : List (LLVMType × Operand) → List (Option ParamAttr) → Bool
  | [], _ => true
  | (ty, _) :: ps, a :: as => extAttrOK ty a && argAttrsSafe ps as
  | (ty, _) :: ps, [] => extAttrOK ty none && argAttrsSafe ps []

/-- Whether an instruction avoids unannotated narrow (`i1`/`i8`/`i16`) call-site arguments or
    return values on targets whose C ABI extends them. -/
def instrCallExtAttrSafe : LLVMInstr → Bool
  | .call _ retTy callee args _ retExtAttr argExtAttrs =>
    if isIntrinsicCallee callee then true
    else extAttrOK retTy retExtAttr && argAttrsSafe args argExtAttrs
  | _ => true

/-- Decidable check that `m` has zero unannotated narrow-integer call sites on extending targets. -/
def callSiteExtAttrSafe (arch : TargetArch) (m : LLVMModule) : Bool :=
  if !extendsNarrowArgs arch then true
  else m.fns.all fun fn => fn.blocks.all fun blk => blk.body.all instrCallExtAttrSafe

private theorem extAttrOfTy_eq (ty : LLVMType) :
    PP.extAttrOfTy ty = none ∨ PP.extAttrOfTy ty = some .zeroext := by
  unfold PP.extAttrOfTy
  split <;> first | exact Or.inr rfl | exact Or.inl rfl

private theorem extAttrOK_self (ty : LLVMType) : extAttrOK ty (PP.extAttrOfTy ty) = true := by
  rcases extAttrOfTy_eq ty with h | h
  · unfold extAttrOK; rw [h]; rfl
  · unfold extAttrOK; rw [h]; rfl

private theorem extAttrOK_annot (ty : LLVMType) (a : Option ParamAttr) :
    extAttrOK ty (if (PP.extAttrOfTy ty).isSome then keepExtAttr a <|> PP.extAttrOfTy ty else none) = true := by
  rcases extAttrOfTy_eq ty with h | h
  · unfold extAttrOK
    rw [h]
    rfl
  · unfold extAttrOK
    rw [h]
    cases a with
    | none => rfl
    | some pa => cases pa <;> rfl

private theorem extAttrOfTy_none_of_merge_isNone {ty : LLVMType} {a : Option ParamAttr}
    (h : (if (PP.extAttrOfTy ty).isSome then keepExtAttr a <|> PP.extAttrOfTy ty else none).isNone = true) :
    PP.extAttrOfTy ty = none := by
  rcases extAttrOfTy_eq ty with hty | hty
  · exact hty
  · rw [hty] at h
    cases a with
    | none => simp [keepExtAttr] at h
    | some pa => cases pa <;> simp [keepExtAttr] at h

private theorem extAttrOK_none_of_extAttrOfTy_none {ty : LLVMType}
    (h : PP.extAttrOfTy ty = none) : extAttrOK ty none = true := by
  unfold extAttrOK
  rw [h]
  rfl

private theorem argAttrsSafe_mergeArgAttrs :
    ∀ (args : List (LLVMType × Operand)) (attr : List (Option ParamAttr)),
      argAttrsSafe args (mergeArgAttrs args attr) = true
  | [], _ => rfl
  | (ty, _) :: ps, a :: as => by
    simp only [mergeArgAttrs, argAttrsSafe, extAttrOK_annot, Bool.true_and]
    exact argAttrsSafe_mergeArgAttrs ps as
  | (ty, _) :: ps, [] => by
    simp only [mergeArgAttrs, argAttrsSafe, extAttrOK_self, Bool.true_and]
    exact argAttrsSafe_mergeArgAttrs ps []

private theorem argAttrsSafe_nil_of_merge_none :
    ∀ (args : List (LLVMType × Operand)) (attr : List (Option ParamAttr)),
      (mergeArgAttrs args attr).all (fun a => a.isNone) = true →
      argAttrsSafe args [] = true
  | [], _, _ => rfl
  | (ty, _) :: ps, a :: as, h => by
    simp only [mergeArgAttrs, List.all_cons, Bool.and_eq_true] at h
    simp only [argAttrsSafe, Bool.and_eq_true]
    exact ⟨extAttrOK_none_of_extAttrOfTy_none (extAttrOfTy_none_of_merge_isNone h.1),
      argAttrsSafe_nil_of_merge_none ps as h.2⟩
  | (ty, _) :: ps, [], h => by
    simp only [mergeArgAttrs, List.all_cons, Bool.and_eq_true] at h
    simp only [argAttrsSafe, Bool.and_eq_true]
    exact ⟨extAttrOK_none_of_extAttrOfTy_none (Option.isNone_iff_eq_none.1 h.1),
      argAttrsSafe_nil_of_merge_none ps [] h.2⟩

private theorem argAttrsSafe_callArgExtAttrs (args : List (LLVMType × Operand))
    (attr : List (Option ParamAttr)) :
    argAttrsSafe args (callArgExtAttrs args attr) = true := by
  unfold callArgExtAttrs
  by_cases h : (mergeArgAttrs args attr).all (fun a => a.isNone) = true
  · simp only [h, ↓reduceIte]
    exact argAttrsSafe_nil_of_merge_none args attr h
  · have h' : (mergeArgAttrs args attr).all (fun a => a.isNone) = false := Bool.eq_false_iff.2 h
    simp only [h']
    exact argAttrsSafe_mergeArgAttrs args attr

private theorem instrCallExtAttrSafe_call (dst? : Option RegName) (retTy : LLVMType)
    (callee : GlobalSym) (args : List (LLVMType × Operand)) (cc : CallingConv)
    (retExtAttr : Option ParamAttr) (argExtAttrs : List (Option ParamAttr)) :
    instrCallExtAttrSafe
      (.call dst? retTy callee args cc
        (if (PP.extAttrOfTy retTy).isSome then keepExtAttr retExtAttr <|> PP.extAttrOfTy retTy else none)
        (callArgExtAttrs args argExtAttrs)) = true := by
  simp only [instrCallExtAttrSafe]
  split
  · rfl
  · rw [Bool.and_eq_true]
    exact ⟨extAttrOK_annot retTy retExtAttr, argAttrsSafe_callArgExtAttrs args argExtAttrs⟩

private theorem instrCallExtAttrSafe_call_intrinsic (dst? : Option RegName) (retTy : LLVMType)
    (callee : GlobalSym) (args : List (LLVMType × Operand)) (cc : CallingConv)
    (retExtAttr : Option ParamAttr) (argExtAttrs : List (Option ParamAttr))
    (h : isIntrinsicCallee callee = true) :
    instrCallExtAttrSafe (.call dst? retTy callee args cc retExtAttr argExtAttrs) = true := by
  simp only [instrCallExtAttrSafe, h, ↓reduceIte]

private theorem instrCallExtAttrSafe_annotateCallInstr :
    ∀ ins : LLVMInstr, instrCallExtAttrSafe (annotateCallInstr ins) = true := by
  intro ins
  cases ins <;> simp only [annotateCallInstr]
  all_goals (try rfl)
  split
  · rename_i h
    exact instrCallExtAttrSafe_call_intrinsic _ _ _ _ _ _ _ h
  · exact instrCallExtAttrSafe_call _ _ _ _ _ _ _

private theorem all_map_iff {α β : Type} (p : β → Bool) (f : α → β) (l : List α) :
    (l.map f).all p = l.all (fun x => p (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.all_cons, ih]

/-- `annotateExtAttrs` annotates every non-intrinsic call site, so the annotated module always
    satisfies `callSiteExtAttrSafe`. -/
theorem callSiteExtAttrSafe_annotateExtAttrs (arch : TargetArch) (m : LLVMModule) :
    callSiteExtAttrSafe arch (annotateExtAttrs arch m) = true := by
  unfold callSiteExtAttrSafe
  by_cases h : extendsNarrowArgs arch = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [functions_eq, all_map_iff, List.all_eq_true]
    intro f _
    have hb : (annotated arch f).blocks = f.blocks.map annotateBlock := by
      unfold annotated
      simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hb, all_map_iff, List.all_eq_true]
    intro b _
    rw [annotateBlock_body, all_map_iff, List.all_eq_true]
    intro i _
    exact instrCallExtAttrSafe_annotateCallInstr i
  · have h' : extendsNarrowArgs arch = false := Bool.eq_false_iff.2 h
    simp [h']

/-- `annotateCallInstr` preserves explicit `some .signext` on narrow call-site return and
    argument attributes rather than clobbering them with `zeroext`. -/
theorem annotateCallInstr_preserves_signext
    (dst? : Option RegName) (retTy : LLVMType) (callee : GlobalSym)
    (args : List (LLVMType × Operand)) (cc : CallingConv)
    (argExtAttrs : List (Option ParamAttr))
    (hNonInt : isIntrinsicCallee callee = false)
    (hRetNarrow : (PP.extAttrOfTy retTy).isSome = true)
    (hAllNarrow : args.all (fun p => (PP.extAttrOfTy p.1).isSome) = true)
    (hLen : argExtAttrs.length = args.length)
    (hAllSignext : argExtAttrs.all (fun a => a == some .signext) = true) :
    annotateCallInstr (.call dst? retTy callee args cc (some .signext) argExtAttrs) =
      .call dst? retTy callee args cc (some .signext) argExtAttrs := by
  have hMerge : ∀ (ps : List (LLVMType × Operand)) (as : List (Option ParamAttr)),
      ps.all (fun p => (PP.extAttrOfTy p.1).isSome) = true →
      as.length = ps.length →
      as.all (fun a => a == some .signext) = true →
      mergeArgAttrs ps as = as := by
    intro ps
    induction ps with
    | nil =>
      intro as _ hL _
      cases as with
      | nil => rfl
      | cons _ _ => simp at hL
    | cons p rest ih =>
      intro as hN hL hS
      cases as with
      | nil => simp at hL
      | cons a as' =>
        simp only [List.all_cons, Bool.and_eq_true] at hN hS
        have ha : a = some .signext := by simpa using hS.1
        subst ha
        simp only [mergeArgAttrs, hN.1, ↓reduceIte, keepExtAttr]
        change some ParamAttr.signext :: mergeArgAttrs rest as' = some ParamAttr.signext :: as'
        rw [ih as' hN.2 (by simpa using hL) hS.2]
  have hCallArgs : callArgExtAttrs args argExtAttrs = argExtAttrs := by
    unfold callArgExtAttrs
    rw [hMerge args argExtAttrs hAllNarrow hLen hAllSignext]
    cases argExtAttrs with
    | nil => rfl
    | cons a as' =>
      simp only [List.all_cons, Bool.and_eq_true] at hAllSignext
      have ha : a = some .signext := by simpa using hAllSignext.1
      subst ha
      rfl
  simp only [annotateCallInstr, hNonInt, Bool.false_eq_true, ↓reduceIte, hRetNarrow, keepExtAttr,
    hCallArgs]
  rfl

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
