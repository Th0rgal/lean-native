import LeanNative.Semantics.LCNFEval
import LeanNative.Proofs.Ingest.IngestRel
import LeanNative.Proofs.Ingest.IngestUnfoldHyp

/-!
# Track C (stream C1): the program-level fragment `ProgInFragment`

`DeclInFragment` (`LCNFEval.lean`) is a per-declaration check. Calls need the whole program, because the class
of a call's result is the callee's declared return class and the callee's parameters fix the argument classes.
`ProgInFragment prog callees : Bool` holds when every declaration of `prog` is

* in `DeclInFragment` (`declInFragB`);
* `CalleesCovered` (C4's `IngestUnfoldHyp`, reused, not redefined): every call target is a scalar intrinsic, an
  untabled local declaration with parameters, or a tabled non-local name; and
* call-class correct (`declCallsOK`): at every `let x : T := fap f args`
  - a scalar intrinsic (`matchScalarPrimOp?`) is checked by `declTyped` (`letClsOK` gives its result class);
  - a local declaration `f` (`findLocalIn`, the callee `LCNFEval.fapLocal` runs) is called with argument classes
    equal to its parameter classes (a world-token parameter takes exactly the world-token arguments), and
    `T` has `f`'s return class;
  - a tabled non-local `f` (`tabled`) is called, on the kept arguments, with the classes of the table's
    declared parameter types, and `T` has the class of its declared return type;
  - anything else is rejected.

`ProgInFragment` is a checked predicate, not a hypothesis: nothing here is assumed. The value-conformity of
extern results is the FFI trust boundary `ExtResultsConform` (`LCNFConform.lean`).
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open Lean.Compiler.LCNF (Code Decl Alt Param LetValue Arg)
open LeanNative.IR LeanNative.IR.LCNFIngest
open LeanNative.Semantics LeanNative.Semantics.LCNFImpure

/-- Argument classes against the callee's parameter classes (positionwise): an argument is a world token iff
    its parameter is one, and a non-world argument has its parameter's class. (C4, round 7: a world parameter
    used to accept any argument, since `bindL?` binds `.unit` there; but ingest strips world arguments by the
    *argument's* class and drops world parameters by the *parameter's*, so a non-world argument at a world
    parameter desynchronises the lowered call: `CexWorld.refutesCall`.) -/
def argsFit : List (Option TCls) → List TCls → Bool
  | [], [] => true
  | some a :: as, c :: cs => (c == .void) == (a == .void) && (c == .void || a == c) && argsFit as cs
  | _, _ => false

/-- The arguments `ingest` passes (`CalleeInfo.keep`), on any list. -/
def keepL {α : Type} : List Bool → List α → List α
  | true :: ks, v :: vs => v :: keepL ks vs
  | false :: ks, _ :: vs => keepL ks vs
  | _, _ => []

/-- Call of the local declaration `dd` binding a variable of class `dc`. -/
def localCallOK (dd : Decl .impure) (Γ : TEnv) (args : Array (Arg .impure)) (dc : TCls) : Bool :=
  match paramCls? dd.params.toList, tclsOf? (retTypeExpr (dd.params.size + 4) dd.type) with
  | some cs, some r => argsFit (args.toList.map (argCls Γ)) cs && dc == r
  | _, _ => false

/-- Call of the tabled non-local callee `info` binding a variable of class `dc`: the kept arguments have the
    classes of the declared parameter types, and the result class is the declared return class. -/
def extCallOK (info : CalleeInfo) (Γ : TEnv) (args : Array (Arg .impure)) (dc : TCls) : Bool :=
  args.size == info.keep.length &&
    keepL info.keep (args.toList.map (argCls Γ)) == info.params.map (fun t => some (lnirCls t)) &&
    dc == lnirCls info.retTy

/-- Call-site class check of `fap fn args` binding a variable of class `dc`. -/
def callOK (decls : List (Decl .impure)) (callees : List (Lean.Name × CalleeInfo)) (Γ : TEnv)
    (dc : TCls) (fn : Lean.Name) (args : Array (Arg .impure)) : Bool :=
  if (matchScalarPrimOp? fn).isSome then true
  else match findLocalIn decls fn with
    | some dd => localCallOK dd Γ args dc
    | none =>
      match tabled callees fn with
      | some info => extCallOK info Γ args dc
      | none => false

/-- Call-site check of one `let` value (only `fap` has a call). -/
def letCallsOK (decls : List (Decl .impure)) (callees : List (Lean.Name × CalleeInfo)) (Γ : TEnv)
    (dc : TCls) : LetValue .impure → Bool
  | .fap fn args _ => callOK decls callees Γ dc fn args
  | .pap .. => false
  | _ => true

/-- Fuel-bounded call-site check, threading the class environment exactly like `typedAux`. -/
def callsAux (decls : List (Decl .impure)) (callees : List (Lean.Name × CalleeInfo)) :
    Nat → TEnv → Code .impure → Bool
  | 0, _, _ => false
  | fuel + 1, Γ, c =>
    match c with
    | .let d k =>
      match tclsOf? d.type with
      | some dc =>
        letCallsOK decls callees Γ dc d.value && callsAux decls callees fuel ((d.fvarId, dc) :: Γ) k
      | none => false
    | .jp (.mk _ _ ps _ body) k =>
      match paramCls? ps.toList with
      | some cs => callsAux decls callees fuel (bindCls ps.toList cs Γ) body && callsAux decls callees fuel Γ k
      | none => false
    | .cases (.mk _ _ _ alts) => alts.toList.all fun alt => callsAux decls callees fuel Γ alt.getCode
    | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k | .inc _ _ _ _ k
    | .dec _ _ _ _ _ k | .del _ k => callsAux decls callees fuel Γ k
    | .jmp _ _ | .return _ | .unreach _ => true
    | .fun .. => false

/-- Every call of the declaration's body is class-correct, from its parameter classes. -/
def declCallsOK (decls : List (Decl .impure)) (callees : List (Lean.Name × CalleeInfo))
    (d : Decl .impure) : Bool :=
  match d.value with
  | .code c =>
    match paramCls? d.params.toList with
    | some cs => callsAux decls callees 16384 (bindCls d.params.toList cs []) c
    | none => false
  | .extern _ => false

/-- **The program-level fragment.** Every declaration is in `DeclInFragment`, every call target is covered
    (C4's `CalleesCovered`) and every call site is class-correct. A checked `Bool`. -/
def ProgInFragment (prog : LProg) (callees : List (Lean.Name × CalleeInfo)) : Bool :=
  prog.decls.all fun d =>
    declInFragB d && CalleesCovered prog.decls callees d && declCallsOK prog.decls callees d

theorem ProgInFragment_iff {prog : LProg} {callees : List (Lean.Name × CalleeInfo)} :
    ProgInFragment prog callees = true ↔ ∀ d ∈ prog.decls,
      DeclInFragment d ∧ CalleesCovered prog.decls callees d = true ∧ declCallsOK prog.decls callees d = true := by
  unfold ProgInFragment
  rw [List.all_eq_true]
  refine forall_congr' fun d => forall_congr' fun _ => ?_
  simp only [Bool.and_eq_true, DeclInFragment, and_assoc]

theorem ProgInFragment.decl {prog : LProg} {callees : List (Lean.Name × CalleeInfo)}
    (h : ProgInFragment prog callees = true) {d : Decl .impure} (hd : d ∈ prog.decls) :
    DeclInFragment d := ((ProgInFragment_iff.1 h) d hd).1

/-! ## Witnesses and rejections (all by `decide`) -/

section Witnesses

private def wY : FVarId := ⟨`y⟩
private def wX : FVarId := ⟨`x⟩
private def u8Ty : Lean.Expr := Lean.mkConst ``UInt8
private def objTy : Lean.Expr := Lean.mkConst `Obj
private def wC : Lean.Compiler.LCNF.CtorInfo := { name := `C, cidx := 0, size := 0, usize := 0, ssize := 0 }

private def mkDecl (n : Lean.Name) (pty rty : Lean.Expr) (c : Code .impure) : Decl .impure :=
  { name := n, levelParams := [], type := rty, params := #[⟨wY, `y, pty, false⟩], safe := true,
    value := .code c, recursive := false, inlineAttr? := none }

/-- The counterexample `let x : UInt8 := g y` (here `g : Obj → Obj`) followed by a scalar `cases x`. -/
def callCexMain : Decl .impure :=
  mkDecl `main objTy u8Ty
    (.let ⟨wX, `x, u8Ty, .fap `g #[.fvar wY]⟩
      (.cases ⟨`T, u8Ty, wX, #[.ctorAlt wC (.return wX)]⟩))

def callCexG : Decl .impure := mkDecl `g objTy objTy (.return wY)

def callCexProg : LProg := { decls := [callCexMain, callCexG] }

/-- Each declaration is in `DeclInFragment` and `CalleesCovered`: only the call-site class check rejects. -/
theorem callCex_decls_ok :
    declInFragB callCexMain = true ∧ declInFragB callCexG = true ∧
    CalleesCovered callCexProg.decls [] callCexMain = true ∧
    CalleesCovered callCexProg.decls [] callCexG = true := by decide

/-- `g` returns an object but `x : UInt8`: rejected by `declCallsOK`, hence by `ProgInFragment`. -/
theorem callCex_rejected : declCallsOK callCexProg.decls [] callCexMain = false := by decide

theorem callCex_prog_rejected : ProgInFragment callCexProg [] = false := by decide

/-- The same program with `g : UInt8 → UInt8` is accepted. -/
def callOkProg : LProg :=
  { decls := [mkDecl `main u8Ty u8Ty (.let ⟨wX, `x, u8Ty, .fap `g #[.fvar wY]⟩ (.return wX)),
              mkDecl `g u8Ty u8Ty (.return wY)] }

theorem callOk_accepted : ProgInFragment callOkProg [] = true := by decide

/-- Argument of the wrong class (`g : UInt8 → UInt8` called on an object) is rejected. -/
def callBadArgProg : LProg :=
  { decls := [mkDecl `main objTy u8Ty (.let ⟨wX, `x, u8Ty, .fap `g #[.fvar wY]⟩ (.return wX)),
              mkDecl `g u8Ty u8Ty (.return wY)] }

theorem callBadArg_rejected : ProgInFragment callBadArgProg [] = false := by decide

/-- An untabled non-prim target is rejected (this matches `CalleesCovered`). -/
def callUntabledProg : LProg :=
  { decls := [mkDecl `main objTy objTy (.let ⟨wX, `x, objTy, .fap `h #[.fvar wY]⟩ (.return wX))] }

theorem callUntabled_rejected : ProgInFragment callUntabledProg [] = false := by decide

/-- A tabled extern `g : Obj → _` returning `retTy`, called as `let x : UInt8 := g y`. -/
def extInfo (retTy : LNIRType) : CalleeInfo :=
  { sym := "g", keep := [true], params := [.obj], retTy := retTy, arity := 1, isExtern := false }

def extCallProg : LProg :=
  { decls := [mkDecl `main objTy u8Ty (.let ⟨wX, `x, u8Ty, .fap `g #[.fvar wY]⟩ (.return wX))] }

theorem extCall_object_result_rejected :
    ProgInFragment extCallProg [(`g, extInfo .obj)] = false := by decide

theorem extCall_word_result_accepted :
    ProgInFragment extCallProg [(`g, extInfo (.scalar .i8))] = true := by decide

theorem extCall_wrong_param_rejected :
    ProgInFragment extCallProg [(`g, { extInfo (.scalar .i8) with params := [.scalar .i8] })] = false := by decide

end Witnesses

end LeanNative.Proofs.Ingest
