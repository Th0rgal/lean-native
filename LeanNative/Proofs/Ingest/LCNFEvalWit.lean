import LeanNative.Semantics.LCNFEval
import LeanNative.Proofs.IngestAndLoweringProofs
import LeanNative.Proofs.Ingest.IngestUnfoldCex
import LeanNative.Proofs.Ingest.IngestRelReset
import LeanNative.Proofs.Ingest.IngestSimPrimWorld

/-!
# `LCNFEval` witnesses (`LeanNative.Proofs.Ingest.LCNFEvalWit`)

- Positive witness: `sampleImpureAddOneLCNF` (`inc64`) evaluates to `x + 1` under `LCNFEval`, from
  Lean's own `UInt64.add` (`lcnfScalarFap`).
- Refuted mutant: the same body with `UInt64.sub` cannot meet the `x + 1` postcondition.
- `del` fidelity witness: `lean_del_object` frees only the cell, so a field projected before `del`
  stays live (why `InFragment` rejects `del` while ingest lowers it to `rcDec`).
-/

namespace LeanNative.Proofs.Ingest.LCNFEvalWit

open Lean.Compiler.LCNF (Code LetDecl Arg Decl)
open LeanNative.IR
open LeanNative.IR.LCNFIngest
open LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

private def fvX : Lean.FVarId := { name := `x0 }
private def fvOne : Lean.FVarId := { name := `c1 }
private def fvRes : Lean.FVarId := { name := `r2 }
private def u64Expr : Lean.Expr := Lean.mkConst `UInt64

/-- The body of `sampleImpureAddOneLCNF`, with the primitive as a parameter. -/
def inc64BodyWith (prim : Lean.Name) : Code .impure :=
  .let { fvarId := fvOne, binderName := `one, type := u64Expr, value := .lit (.uint64 1) }
    (.let { fvarId := fvRes, binderName := `res, type := u64Expr,
            value := .fap prim #[.fvar fvX, .fvar fvOne] }
      (.return fvRes))

theorem inc64_value : sampleImpureAddOneLCNF.value = .code (inc64BodyWith ``UInt64.add) := rfl

theorem inc64_bind (x : BitVec 64) :
    bindL? sampleImpureAddOneLCNF.params.toList [.word .i64 x] [] = some [(fvX, .word .i64 x)] := rfl

theorem inc64_inFragment : DeclInFragment sampleImpureAddOneLCNF := by
  unfold DeclInFragment
  decide

/-- Positive witness: `inc64 x` returns `x + 1` and leaves the heap unchanged, for every `x`. -/
theorem inc64_lcnfEval (prog : LProg) (x : BitVec 64) (h : Heap) :
    LCNFEval prog [(fvX, .word .i64 x)] [] h (inc64BodyWith ``UInt64.add)
      (fun v h' => v = .word .i64 (x + 1#64) ∧ h' = h) :=
  .lit rfl rfl (.fapPrim rfl rfl rfl (.ret rfl rfl ⟨rfl, rfl⟩))

/-- Refuted mutant: with `UInt64.sub`, `inc64 0` cannot return `1`. -/
theorem inc64_sub_mutant_refuted (prog : LProg) (h : Heap) :
    ¬ LCNFEval prog [(fvX, .word .i64 0#64)] [] h (inc64BodyWith ``UInt64.sub)
      (fun v _ => v = .word .i64 1#64) := by
  intro hE
  cases hE with
  | lit hv hl hk =>
    cases hv
    cases hl
    cases hk with
    | fapPrim hv hargs hprim hk =>
      cases hv
      cases hargs
      cases hprim
      cases hk with
      | ret hx _ hQ =>
        cases hx
        exact absurd hQ (by decide)
    | fapLocal hv _ hnp => cases hv; exact absurd (hnp [.word .i64 0#64, .word .i64 0#64]) (by decide)
    | fapExt hv _ hnp => cases hv; exact absurd (hnp [.word .i64 0#64, .word .i64 0#64]) (by decide)
    | _ => contradiction
  | _ => contradiction

/-! ## `del` fidelity: why `InFragment` rejects `del` -/

private def fvY : Lean.FVarId := { name := `y1 }
private def objExpr : Lean.Expr := Lean.mkConst `obj

/-- `let y := oproj[0] x; del x; return y` (the hot path `ExpandResetReuse` produces after taking a field). -/
def delBody : Code .impure :=
  .let { fvarId := fvY, binderName := `y, type := objExpr, value := .oproj 0 fvX } (.del fvX (.return fvY))

/-- `x ↦ cell 0` (rc 1) whose only field is `cell 1` (rc 1). -/
def delHeap : Heap :=
  { cells := [(0, { rc := 1, tag := 0, objs := [.ptr 1], scalars := [] }),
              (1, { rc := 1, tag := 0, objs := [], scalars := [] })], nextAddr := 2 }

/-- Under `lean_del_object`, the projected field survives and is returned. -/
theorem del_keeps_field (prog : LProg) :
    LCNFEval prog [(fvX, .ptr 0)] [] delHeap delBody (fun v _ => v = .ptr 1) :=
  .oproj rfl rfl rfl rfl (.delPtr rfl rfl (.ret rfl (by decide) rfl))

/-- The `rcDec` image ingest emits for `del` also frees the field, so the same return is stuck. -/
theorem del_as_rcDec_stuck (prog : ProgEnv) (Q : Val → Heap → Prop) :
    ¬ OmniEval prog [(0, .ptr 0)] [] delHeap
      (.letOp 1 .obj (.projObj 0) [0] (.rcDec 0 1 (.ret 1))) Q := by
  intro hE
  cases hE with
  | letOp hA hO hK =>
    rw [show ([0] : List VarId).mapM (VarEnv.lookup? [(0, Val.ptr 0)]) = some [.ptr 0] from rfl] at hA
    cases hA
    rw [show evalPrimOp (.projObj 0) [.ptr 0] delHeap = some (.ptr 1) from rfl] at hO
    cases hO
    cases hK with
    | rcDec hS hD hK2 =>
      rw [show VarEnv.lookup? (VarEnv.bind [(0, Val.ptr 0)] 1 (.ptr 1)) 0 = some (.ptr 0) from rfl] at hS
      cases hS
      rw [show heapRcDec delHeap (.ptr 0) 1 = some { cells := [], nextAddr := 2 } by
        simp [heapRcDec, heapRcDecAux, heapRcDecList, delHeap, Heap.lookup?, Heap.eraseCell]] at hD
      cases hD
      cases hK2 with
      | ret hx hwf _ =>
        rw [show VarEnv.lookup? (VarEnv.bind [(0, Val.ptr 0)] 1 (.ptr 1)) 1 = some (.ptr 1) from rfl] at hx
        cases hx
        exact absurd hwf (by decide)

/-- This is exactly what `lowerImpureCode` emits for `delBody` (with `x ↦ 0`). -/
theorem del_ingest_image :
    (lowerImpureCode 16384 { vars := [(fvX, 0, .obj)], nextVar := 1 } delBody).map (·.1) =
      .ok (.letOp 1 .obj (.projObj 0) [0] (.rcDec 0 1 (.ret 1))) := by
  rfl

/-! ## The two C4 counterexamples (`IngestUnfoldCex`) are outside `DeclInFragment`

Both are in the code-level `InFragment` (`Cex.cex_inFragment`, `Cex.cexBool_inFragment`); the class check
`declTyped` rejects them for every declaration whose body they are, whatever its parameters. -/

/-- Untyped copy: `let x : UInt8 := y` with `y` an object is rejected, under any class environment. -/
theorem cex_untyped_typed_false (Γ : TEnv) (J : List (Lean.FVarId × List TCls)) (r : TCls) :
    typedAux 16384 Γ J r Cex.cexCode = false := by
  have h1 : tclsOf? (.const `Obj []) = some .obj := by decide
  have h2 : tclsOf? (.const `UInt8 []) = some (.word .i8) := by decide
  have h3 : letClsOK Γ .obj (.lit (.nat 0)) = true := rfl
  have hb : (Cex.fy == Cex.fy) = true := by decide
  have h4 : letClsOK ((Cex.fy, .obj) :: Γ) (.word .i8) (.fvar Cex.fy #[]) = false := by
    simp [letClsOK, TEnv.cls, List.find?, hb]
  have key : ∀ n, typedAux (n + 2) Γ J r Cex.cexCode = false := by
    intro n
    simp only [typedAux, Cex.cexCode, h1, h2, h3, h4, Bool.true_and, Bool.false_and]
  exact key 16382

/-- `Bool.false` with `cidx = 1` is rejected, under any class environment. -/
theorem cex_bool_typed_false (Γ : TEnv) (J : List (Lean.FVarId × List TCls)) (r : TCls) :
    typedAux 16384 Γ J r Cex.cexBool = false := by
  have h1 : tclsOf? (.const ``Bool []) = some (.word .i8) := by decide
  have h2 : letClsOK Γ (.word .i8) (.ctor Cex.ciBadFalse #[]) = false := by
    simp [letClsOK, isBoolCtor, boolCidxOK, Cex.ciBadFalse]
  have key : ∀ n, typedAux (n + 1) Γ J r Cex.cexBool = false := by
    intro n
    simp only [typedAux, Cex.cexBool, h1, h2, Bool.false_and]
  exact key 16383

theorem cex_untyped_not_inFragment {d : Decl .impure} (hv : d.value = .code Cex.cexCode) :
    ¬ DeclInFragment d := by
  intro h
  obtain ⟨-, c, hc, -, hT, -⟩ := DeclInFragment_iff.mp h
  rw [hv] at hc
  cases hc
  revert hT
  unfold declTyped
  split <;> simp [cex_untyped_typed_false]

theorem cex_bool_not_inFragment {d : Decl .impure} (hv : d.value = .code Cex.cexBool) :
    ¬ DeclInFragment d := by
  intro h
  obtain ⟨-, c, hc, -, hT, -⟩ := DeclInFragment_iff.mp h
  rw [hv] at hc
  cases hc
  revert hT
  unfold declTyped
  split <;> simp [cex_bool_typed_false]

/-- A concrete declaration around each counterexample, rejected by `decide`. -/
def cexDecl (c : Code .impure) : Decl .impure :=
  { name := `cex, levelParams := [], type := Lean.mkConst `obj, params := #[], safe := true,
    value := .code c, recursive := false, inlineAttr? := none }

theorem cexDecl_untyped_rejected : declInFragB (cexDecl Cex.cexCode) = false := by decide

theorem cexDecl_bool_rejected : declInFragB (cexDecl Cex.cexBool) = false := by decide

/-! ## The folded `reset` discipline is C3's `ResetDisciplined` -/

theorem rdArgMentions_eq (fv : Lean.FVarId) : rdArgMentions fv = Proofs.Ingest.argMentions fv := by
  funext a; cases a <;> rfl

theorem rdLetValueMentions_eq (fv : Lean.FVarId) :
    rdLetValueMentions fv = Proofs.Ingest.letValueMentions fv := by
  funext v
  cases v <;> simp only [rdLetValueMentions, Proofs.Ingest.letValueMentions, rdArgMentions_eq]

theorem rdHeapFree_eq : rdHeapFree = Proofs.Ingest.heapFreeLetValue := by
  funext v
  cases v <;> rfl

theorem rdCodeMentions_eq (fv : Lean.FVarId) :
    ∀ n c, rdCodeMentions fv n c = Proofs.Ingest.codeMentions fv n c
  | 0, _ => rfl
  | n + 1, c => by
    have ih := rdCodeMentions_eq fv n
    cases c with
    | jp f k =>
      cases f
      simp only [rdCodeMentions, Proofs.Ingest.codeMentions, ih]
    | cases cs =>
      cases cs
      simp only [rdCodeMentions, Proofs.Ingest.codeMentions, ih]
    | _ =>
      simp only [rdCodeMentions, Proofs.Ingest.codeMentions, ih, rdLetValueMentions_eq, rdArgMentions_eq]

theorem rdWindowOK_eq (tok x : Lean.FVarId) (n : Nat) :
    ∀ m c, rdWindowOK tok x n m c = Proofs.Ingest.resetWindowOK tok x n m c
  | 0, _ => rfl
  | m + 1, c => by
    have ih := rdWindowOK_eq tok x n m
    cases c with
    | «let» d k =>
      obtain ⟨fv, bn, ty, v⟩ := d
      cases v <;> simp only [rdWindowOK, Proofs.Ingest.resetWindowOK, ih, rdCodeMentions_eq,
        rdLetValueMentions_eq, rdArgMentions_eq, rdHeapFree_eq]
    | dec y q ch p o k => simp only [rdWindowOK, Proofs.Ingest.resetWindowOK, rdCodeMentions_eq]
    | _ => rfl

/-- `resetDisciplined` (in `DeclInFragment`) is exactly C3's `ResetDisciplined`. -/
theorem resetDisciplined_eq : ∀ n c, resetDisciplined n c = Proofs.Ingest.ResetDisciplined n c
  | 0, _ => rfl
  | n + 1, c => by
    have ih := resetDisciplined_eq n
    cases c with
    | «let» d k =>
      obtain ⟨fv, bn, ty, v⟩ := d
      cases v <;> simp only [resetDisciplined, Proofs.Ingest.ResetDisciplined, ih, rdWindowOK_eq]
    | jp f k =>
      cases f
      simp only [resetDisciplined, Proofs.Ingest.ResetDisciplined, ih]
    | cases cs =>
      cases cs
      simp only [resetDisciplined, Proofs.Ingest.ResetDisciplined, ih]
    | _ => simp only [resetDisciplined, Proofs.Ingest.ResetDisciplined, ih]

/-! ## World parameters (C2's `WorldParamsVoid`, folded in as the checked `worldParamsVoid`) -/

/-- `worldParamsVoid` is C2's `WorldParamsVoid`. -/
theorem worldParamsVoid_iff (ps : List (Lean.Compiler.LCNF.Param .impure)) :
    worldParamsVoid ps = true ↔ Proofs.Ingest.WorldParamsVoid ps := by
  unfold worldParamsVoid Proofs.Ingest.WorldParamsVoid
  rw [List.all_eq_true]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  cases hc : classifyImpureType? p.type with
  | error e => simp
  | ok t => cases t <;> simp

/-- Smallest counterexample: a parameter of type `lcVoid Nat` (an `.app`). Ingest erases it as a world token
    (`classifyImpureType? = .ok .unit`) but `bindL?` binds the argument, since the type is not literally
    `lcVoid`. -/
def worldCexParam : Lean.Compiler.LCNF.Param .impure :=
  { fvarId := ⟨`w⟩, binderName := `w, type := .app (Lean.mkConst ``lcVoid) (Lean.mkConst `Nat),
    borrow := false }

theorem worldCexParam_ingest_erases : classifyImpureType? worldCexParam.type = .ok .unit := by rfl

theorem worldCexParam_not_void : isVoidType worldCexParam.type = false := by decide

theorem worldParamsVoid_counterexample : worldParamsVoid [worldCexParam] = false := by decide

/-- A declaration around the counterexample is rejected by `declInFragB`. -/
def worldCexDecl : Decl .impure :=
  { name := `worldCex, levelParams := [], type := Lean.mkConst `Nat, params := #[worldCexParam],
    safe := true, value := .code (.unreach (Lean.mkConst `Nat)), recursive := false, inlineAttr? := none }

theorem worldCexDecl_rejected : declInFragB worldCexDecl = false := by decide

theorem worldCexDecl_not_inFragment : ¬ DeclInFragment worldCexDecl := by
  unfold DeclInFragment; rw [worldCexDecl_rejected]; decide

/-! ## `reuse` is outside the fragment (`noReuse`)

C3's tag counterexample: a cell with tag 0 and one object field, then `reset 1 x; reuse t (ctor cidx 1) false [z]`,
then `cases`. With `update = false`, `LCNFEval.reuseInPlace` keeps the old tag (`cases` takes alternative 0) while
ingest's `LNIR0` `heapReuse` writes `c.cidx` (alternative 1). The declaration passes every other clause of
`declInFragB`; only `noReuse` rejects it. -/

private def fvRX : Lean.FVarId := ⟨`rx⟩
private def fvRZ : Lean.FVarId := ⟨`rz⟩
private def fvRT : Lean.FVarId := ⟨`rt⟩
private def fvRR : Lean.FVarId := ⟨`rr⟩

def ciR0 : Lean.Compiler.LCNF.CtorInfo := { name := `R0, cidx := 0, size := 1, usize := 0, ssize := 0 }
def ciR1 : Lean.Compiler.LCNF.CtorInfo := { name := `R1, cidx := 1, size := 1, usize := 0, ssize := 0 }

/-- `let t := reset 1 x; let r := reuse t (R1 z) (update = false); cases r | R0 => z | R1 => r`. -/
def reuseTagCode : Code .impure :=
  .let ⟨fvRT, `t, .const `Obj [], .reset 1 fvRX⟩
    (.let ⟨fvRR, `r, .const `Obj [], .reuse fvRT ciR1 false #[.fvar fvRZ]⟩
      (.cases ⟨`T, .const `Obj [], fvRR, #[.ctorAlt ciR0 (.return fvRZ), .ctorAlt ciR1 (.return fvRR)]⟩))

def reuseTagDecl : Decl .impure :=
  { name := `reuseTag, levelParams := [], type := Lean.mkConst `Obj,
    params := #[⟨fvRX, `x, Lean.mkConst `Obj, false⟩, ⟨fvRZ, `z, Lean.mkConst `Obj, false⟩],
    safe := true, value := .code reuseTagCode, recursive := false, inlineAttr? := none }

/-- Every clause but `noReuse` holds, and `noReuse` fails: the only reason for rejection is the `reuse`. -/
theorem reuseTag_only_noReuse :
    InFragment reuseTagCode = true ∧ declTyped reuseTagDecl reuseTagCode = true ∧
    worldParamsVoid reuseTagDecl.params.toList = true ∧ resetDisciplined 16384 reuseTagCode = true ∧
    noReuse 16384 reuseTagCode = false := by
  decide

theorem reuseTagDecl_rejected : declInFragB reuseTagDecl = false := by decide

theorem reuseTagDecl_not_inFragment : ¬ DeclInFragment reuseTagDecl := by
  unfold DeclInFragment; rw [reuseTagDecl_rejected]; decide

/-- Every declaration of the fragment is `reuse`-free. -/
theorem declInFragment_noReuse {d : Decl .impure} (h : DeclInFragment d) :
    ∃ c, d.value = .code c ∧ noReuse 16384 c = true := by
  obtain ⟨-, c, hv, -, -, -, hn, -⟩ := DeclInFragment_iff.1 h
  exact ⟨c, hv, hn⟩

end LeanNative.Proofs.Ingest.LCNFEvalWit
