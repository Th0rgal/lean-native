import LeanNative.IR.LCNFIngest
import LeanNative.Backend.RuntimeAbi
import LeanNative.Backend.LLVMLower
import LeanNative.Semantics.Wave1Specs
import LeanNative.Proofs.IngestAndLoweringProofs
import LeanNative.Proofs.LLVMAst.ModuleRoundtripProofs

/-!
# Wave 1 Row 1: closure lowering (`LeanNative.Proofs.Wave1ClosureLoweringProofs`)

`LetValue.pap` and `LetValue.fvar` lower through `LCNFIngest` to `PrimOp.fnAddr`,
`lean_native_rt_alloc_closure`, `lean_native_rt_closure_set`, and `lean_native_rt_apply_{1..16}`.

1. The runtime ABI accepts exactly those shim signatures.
2. Concrete impure LCNF declarations lower 1-to-1 (`rfl`), and the lowered module passes
   `lowerModuleChecked` and roundtrips through `PP.ppModule` / `parseModule`.
3. A `ProgEnv.extCall` model of the three shims over `Heap` meets `Wave1Specs.closureApplyContract`,
   and the lowered code runs under `OmniEval` for under-application, exact saturation, and
   over-application.
4. Dropping the `closure_set` from the lowered `.pap` breaks `RefinesOn`.
-/

namespace LeanNative.Proofs.Wave1Closure

open Lean (Name FVarId Expr mkConst)
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.RuntimeAbi
open LeanNative.Backend.LLVMLower
open LeanNative.Semantics
open LeanNative.Semantics.Wave1Specs

/-! ## 1. Runtime ABI -/

/-- The sixteen `lean_apply_n` forwarders, in arity order. -/
def applyShims : List String :=
  [ "lean_native_rt_apply_1", "lean_native_rt_apply_2", "lean_native_rt_apply_3"
  , "lean_native_rt_apply_4", "lean_native_rt_apply_5", "lean_native_rt_apply_6"
  , "lean_native_rt_apply_7", "lean_native_rt_apply_8", "lean_native_rt_apply_9"
  , "lean_native_rt_apply_10", "lean_native_rt_apply_11", "lean_native_rt_apply_12"
  , "lean_native_rt_apply_13", "lean_native_rt_apply_14", "lean_native_rt_apply_15"
  , "lean_native_rt_apply_16" ]

theorem allocClosure_abi :
    validateRuntimeShimCall "lean_native_rt_alloc_closure" [.ptr 0, .int .i32, .int .i32] (.ptr 0) = true := by
  decide

theorem closureSet_abi :
    validateRuntimeShimCall "lean_native_rt_closure_set" [.ptr 0, .int .i32, .ptr 0] .void = true := by
  decide

/-- `apply_n` takes the closure and `n` boxed arguments and returns a boxed result. -/
theorem applyShims_abi :
    applyShims.zipIdx.all (fun (s, i) =>
      validateRuntimeShimCall s (List.replicate (i + 2) (.ptr 0)) (.ptr 0)) = true := by
  decide

/-- Wrong arity, wrong result type, and an unregistered arity are rejected. -/
theorem closureShims_reject_bad_abi :
    validateRuntimeShimCall "lean_native_rt_apply_1" [.ptr 0, .ptr 0, .ptr 0] (.ptr 0) = false ∧
    validateRuntimeShimCall "lean_native_rt_alloc_closure" [.ptr 0, .int .i32, .int .i32] (.int .i64) = false ∧
    validateRuntimeShimCall "lean_native_rt_closure_set" [.ptr 0, .int .i32] .void = false ∧
    validateRuntimeShimCall "lean_native_rt_apply_17" (List.replicate 18 (.ptr 0)) (.ptr 0) = false := by
  decide

/-! ## 2. Ingest and lowering -/

def objTy : Expr := mkConst `obj

def objParam (n : Name) : Lean.Compiler.LCNF.Param .impure :=
  { fvarId := { name := n }, binderName := n, type := objTy, borrow := false }

def impureDecl (nm : Name) (ps : List Name) (body : Lean.Compiler.LCNF.Code .impure) :
    Lean.Compiler.LCNF.Decl .impure :=
  { toSignature := { name := nm, levelParams := [], type := objTy, params := (ps.map objParam).toArray, safe := true }
    value := .code body, recursive := false, inlineAttr? := none }

def letObj (n : Name) (v : Lean.Compiler.LCNF.LetValue .impure) (k : Lean.Compiler.LCNF.Code .impure) :
    Lean.Compiler.LCNF.Code .impure :=
  .let { fvarId := { name := n }, binderName := n, type := objTy, value := v } k

def fvarOf (n : Name) : FVarId := { name := n }

def objCallee (sym : String) (ar : Nat) : CalleeInfo :=
  { sym := sym, keep := List.replicate ar true, params := List.replicate ar .obj, retTy := .obj
    arity := ar, isExtern := false }

/-- `k2 a b := a` and `id1 a := a`, as the ingest sees them through `getImpureSignature?`. -/
def closureCallees : List (Name × CalleeInfo) :=
  [(`k2, objCallee "l_k2" 2), (`id1, objCallee "l_id1" 1)]

def objP (i : VarId) (n : Name) : LNIR0.Param := { id := i, name := n.toString, ty := .obj, borrow := false }

def i32Lit (n : Nat) : Lit := .word .i32 (BitVec.ofNat 64 n)

/-- `let g := f; return g` (closure value alias, `.fvar f #[]`). -/
def aliasLCNF : Lean.Compiler.LCNF.Decl .impure :=
  impureDecl `alias [`f] (letObj `g (.fvar (fvarOf `f) #[]) (.return (fvarOf `g)))

def aliasLowered : LNIR0.Decl :=
  { name := mangleDeclName "" `alias, params := [objP 0 `f], retTy := .obj, body := .letOp 1 .obj .copy [0] (.ret 1) }

theorem alias_lowers_1to1 : lowerImpureDecl aliasLCNF "" (callees := closureCallees) = .ok aliasLowered := by
  rfl

/-- `let c := k2 a; return c` (`.pap k2 #[a]`). -/
def papLCNF : Lean.Compiler.LCNF.Decl .impure :=
  impureDecl `papK [`a] (letObj `c (.pap `k2 #[.fvar (fvarOf `a)]) (.return (fvarOf `c)))

def papLowered : LNIR0.Decl :=
  { name := mangleDeclName "" `papK, params := [objP 0 `a], retTy := .obj
    body :=
      .letOp 1 .obj (.fnAddr "l_k2") []
        (.letLit 2 (.scalar .i32) (i32Lit 2)
          (.letLit 3 (.scalar .i32) (i32Lit 1)
            (.call 4 .obj "lean_native_rt_alloc_closure" [1, 2, 3]
              (.letLit 5 (.scalar .i32) (i32Lit 0)
                (.call 6 .unit "lean_native_rt_closure_set" [4, 5, 0] (.ret 4)))))) }

theorem pap_lowers_1to1 : lowerImpureDecl papLCNF "" (callees := closureCallees) = .ok papLowered := by
  rfl

/-- `let r := f x; return r` (`.fvar f #[x]`). -/
def applyLCNF : Lean.Compiler.LCNF.Decl .impure :=
  impureDecl `app1 [`f, `x] (letObj `r (.fvar (fvarOf `f) #[.fvar (fvarOf `x)]) (.return (fvarOf `r)))

def applyLowered : LNIR0.Decl :=
  { name := mangleDeclName "" `app1, params := [objP 0 `f, objP 1 `x], retTy := .obj
    body := .call 2 .obj "lean_native_rt_apply_1" [0, 1] (.ret 2) }

theorem apply_lowers_1to1 : lowerImpureDecl applyLCNF "" (callees := closureCallees) = .ok applyLowered := by
  rfl

/-- The three lowered bodies under their C symbols (`l_` + name), with `l_k2` known only
through `externSigs`. -/
def closureModule : LNIR0.Module :=
  { moduleName := "wave1_closures"
    decls :=
      [ { name := "l_alias", params := [{ id := 0, name := "f", ty := .obj }], retTy := .obj
          body := aliasLowered.body }
      , { name := "l_papK", params := [{ id := 0, name := "a", ty := .obj }], retTy := .obj
          body := papLowered.body }
      , { name := "l_app1", params := [{ id := 0, name := "f", ty := .obj }, { id := 1, name := "x", ty := .obj }]
          retTy := .obj, body := applyLowered.body } ]
    externSigs := [("l_k2", [.obj, .obj], .obj)] }

/-- `ValidIdent` from a `Bool` check the kernel evaluates per string. -/
theorem validIdent_of_check {s : String} (h : (!s.toList.isEmpty && s.toList.all isIdentChar) = true) :
    ValidIdent s := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

theorem validHeaderStr_of_check {s : String} (h : s.toList.all (fun c => c != '"' && c != '\n') = true) :
    ValidHeaderStr s := by
  simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact h

/-- A `WellFormed` module passes the roundtrip check without running the parser in a proof. -/
theorem verifyModuleRoundtrip_of_wf {m : LLVMModule} (hwf : WellFormed m) :
    verifyModuleRoundtrip m = some m := by
  simp [verifyModuleRoundtrip, ppModule_roundtrip m hwf]

/-- The LLVM module `assembleModule` produces for `closureModule`. -/
def closureLLVM : LLVMModule :=
  { dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
    triple := "x86_64-unknown-linux-gnu",
    globals := [],
    externs := [{ name := "l_k2",
                  retTy := LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                  paramTys := [LeanNative.Backend.LLVMAst.LLVMType.ptr 0, LeanNative.Backend.LLVMAst.LLVMType.ptr 0] },
                { name := "lean_native_rt_alloc_closure",
                  retTy := LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                  paramTys := [LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                               LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i32),
                               LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i32)] },
                { name := "lean_native_rt_closure_set",
                  retTy := LeanNative.Backend.LLVMAst.LLVMType.void,
                  paramTys := [LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                               LeanNative.Backend.LLVMAst.LLVMType.int (LeanNative.Backend.TargetIR.IntWidth.i32),
                               LeanNative.Backend.LLVMAst.LLVMType.ptr 0] },
                { name := "lean_native_rt_apply_1",
                  retTy := LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                  paramTys := [LeanNative.Backend.LLVMAst.LLVMType.ptr 0, LeanNative.Backend.LLVMAst.LLVMType.ptr 0] }],
    fns := [{ name := "l_alias",
              retTy := LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
              params := [{ name := "v0_0", ty := LeanNative.Backend.LLVMAst.LLVMType.ptr 0, attrs := [] }],
              cc := LeanNative.Backend.LLVMAst.CallingConv.ccc,
              blocks := [{ label := "entry",
                           phis := [],
                           body := [],
                           term := LeanNative.Backend.LLVMAst.Terminator.ret
                                     (some (LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                       LeanNative.Backend.LLVMAst.Operand.reg "v0_0")) }] },
            { name := "l_papK",
              retTy := LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
              params := [{ name := "v0_0", ty := LeanNative.Backend.LLVMAst.LLVMType.ptr 0, attrs := [] }],
              cc := LeanNative.Backend.LLVMAst.CallingConv.ccc,
              blocks := [{ label := "entry",
                           phis := [],
                           body := [LeanNative.Backend.LLVMAst.LLVMInstr.call
                                      (some "v4_1")
                                      (LeanNative.Backend.LLVMAst.LLVMType.ptr 0)
                                      "lean_native_rt_alloc_closure"
                                      [(LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.global "l_k2"),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i32),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i32)
                                          0x00000002#32),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i32),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i32)
                                          0x00000001#32)]
                                      (LeanNative.Backend.LLVMAst.CallingConv.ccc),
                                    LeanNative.Backend.LLVMAst.LLVMInstr.call
                                      none
                                      (LeanNative.Backend.LLVMAst.LLVMType.void)
                                      "lean_native_rt_closure_set"
                                      [(LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.reg "v4_1"),
                                       (LeanNative.Backend.LLVMAst.LLVMType.int
                                          (LeanNative.Backend.TargetIR.IntWidth.i32),
                                        LeanNative.Backend.LLVMAst.Operand.constInt
                                          (LeanNative.Backend.TargetIR.IntWidth.i32)
                                          0x00000000#32),
                                       (LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.reg "v0_0")]
                                      (LeanNative.Backend.LLVMAst.CallingConv.ccc)],
                           term := LeanNative.Backend.LLVMAst.Terminator.ret
                                     (some (LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                       LeanNative.Backend.LLVMAst.Operand.reg "v4_1")) }] },
            { name := "l_app1",
              retTy := LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
              params := [{ name := "v0_0", ty := LeanNative.Backend.LLVMAst.LLVMType.ptr 0, attrs := [] },
                         { name := "v1_1", ty := LeanNative.Backend.LLVMAst.LLVMType.ptr 0, attrs := [] }],
              cc := LeanNative.Backend.LLVMAst.CallingConv.ccc,
              blocks := [{ label := "entry",
                           phis := [],
                           body := [LeanNative.Backend.LLVMAst.LLVMInstr.call
                                      (some "v2_2")
                                      (LeanNative.Backend.LLVMAst.LLVMType.ptr 0)
                                      "lean_native_rt_apply_1"
                                      [(LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.reg "v0_0"),
                                       (LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                        LeanNative.Backend.LLVMAst.Operand.reg "v1_1")]
                                      (LeanNative.Backend.LLVMAst.CallingConv.ccc)],
                           term := LeanNative.Backend.LLVMAst.Terminator.ret
                                     (some (LeanNative.Backend.LLVMAst.LLVMType.ptr 0,
                                       LeanNative.Backend.LLVMAst.Operand.reg "v2_2")) }] }] }

theorem closureLLVM_wf : WellFormed closureLLVM := by
  simp only [WellFormed, WellFormedFn, WellFormedBlock, WellFormedInstr, WellFormedTerm, WellFormedOp,
    WellFormedRawOp, WellFormedParam, WellFormedExtern, KnownExtAttrs, WellFormedPhi, WellFormedGlobal, closureLLVM,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, ne_eq,
    reduceCtorEq, not_false_eq_true, Option.some.injEq, forall_eq']
  repeat' constructor
  all_goals first | exact validHeaderStr_of_check (by decide +kernel) | decide +kernel

theorem closureModule_assembles : assembleModule closureModule .x86_64 = some closureLLVM := by
  decide +kernel

theorem closureModule_lowered : lowerModuleChecked closureModule .x86_64 = some closureLLVM := by
  rw [lowerModuleChecked, closureModule_assembles, Option.bind_some, verifyModuleRoundtrip_of_wf closureLLVM_wf]

/-- The accepted LLVM module prints and parses back to itself. -/
theorem closureModule_roundtrip : parseModule (PP.ppModule closureLLVM) = some closureLLVM :=
  ppModule_roundtrip closureLLVM closureLLVM_wf

/-- Without `l_k2` in `externSigs`, the `fnAddr` has no target and lowering fails closed. -/
theorem closureModule_needs_target :
    lowerModuleChecked { closureModule with externSigs := [] } .x86_64 = none := by
  rfl

/-! ## 3. Runtime model over `Heap` -/

/-- Symbol resolution: the index of the declaration whose C symbol has code-pointer tag `tag`. -/
def declIdxOfTag (ds : List LNIR0.Decl) (tag : Nat) : Option Nat :=
  ds.findIdx? (fun d => fnSymTag d.name == tag)

/-- One unfolding of `ClosureApplySpec`: the `under`, `exact`, and `over` premises on one input,
with the recursive halves of `over` left to the relation. -/
def closureApplyStep (prog : ProgEnv) (clVal : Val) (supplied : List Val) (h : Heap)
    (Q : Val → Heap → Prop) : Prop :=
  supplied ≠ [] ∧ supplied.all (valWellFormed h) = true ∧
  ∃ a o fnIdx arity, clVal = .ptr a ∧ h.lookup? a = some o ∧ closureObj o fnIdx arity ∧
    ((o.objs.length + supplied.length < arity ∧
        ∃ hInc hDec v h', heapIncEach h o.objs = some hInc ∧ heapRcDec hInc clVal 1 = some hDec ∧
          allocClosure hDec fnIdx arity (o.objs ++ supplied) = some (v, h') ∧ Q v h') ∨
      (o.objs.length + supplied.length = arity ∧
        ∃ hInc hDec d calleeEnv, heapIncEach h o.objs = some hInc ∧ heapRcDec hInc clVal 1 = some hDec ∧
          prog.decls[fnIdx]? = some d ∧ d.params.length = arity ∧
          bindParamList d.params (o.objs ++ supplied) [] = some calleeEnv ∧
          OmniEval prog calleeEnv [] hDec d.body Q) ∨
      (arity < o.objs.length + supplied.length ∧
        ∃ Qmid, ClosureApplySpec prog clVal (supplied.take (arity - o.objs.length)) h Qmid ∧
          ∀ vMid hMid, Qmid vMid hMid →
            ClosureApplySpec prog vMid (supplied.drop (arity - o.objs.length)) hMid Q))

/-- The one-step unfolding is an inversion principle for `ClosureApplySpec`. -/
theorem closureApplyStep_contract : closureApplyContract closureApplyStep := by
  intro prog clVal supplied h Q
  constructor
  · rintro ⟨hne, hwf, a, o, f, ar, hcl, hl, ho, hb⟩
    rcases hb with ⟨hlt, hInc, hDec, v, h', hi, hd, hal, hq⟩ | ⟨heq, hInc, hDec, d, env, hi, hd, hD, hlen, hB, hE⟩ |
        ⟨hgt, Qmid, hFirst, hRest⟩
    · exact .under hne hwf hcl hl ho hlt hi hd hal hq
    · exact .exact hne hwf hcl hl ho heq hi hd hD hlen hB hE
    · exact .over hne hwf hcl hl ho hgt hFirst hRest
  · intro hS
    cases hS with
    | under hne hwf hcl hl ho hlt hi hd hal hq =>
      exact ⟨hne, hwf, _, _, _, _, hcl, hl, ho, Or.inl ⟨hlt, _, _, _, _, hi, hd, hal, hq⟩⟩
    | exact hne hwf hcl hl ho heq hi hd hD hlen hB hE =>
      exact ⟨hne, hwf, _, _, _, _, hcl, hl, ho, Or.inr (Or.inl ⟨heq, _, _, _, _, hi, hd, hD, hlen, hB, hE⟩)⟩
    | over hne hwf hcl hl ho hgt hFirst hRest =>
      exact ⟨hne, hwf, _, _, _, _, hcl, hl, ho, Or.inr (Or.inr ⟨hgt, _, hFirst, hRest⟩)⟩

/-- `lean_native_rt_alloc_closure`, `lean_native_rt_closure_set`, and `lean_native_rt_apply_n` on `Heap`.
Allocation resolves the code tag to a declaration index and leaves `nfixed` placeholder slots;
`closure_set` is an exclusive raw store into a tag-245 cell; `apply_n` is `closureApplyStep`. -/
def closureRtExtCall (ds : List LNIR0.Decl) (fn : String) (args : List Val) (h : Heap)
    (Q : Val → Heap → Prop) : Prop :=
  (fn = "lean_native_rt_alloc_closure" ∧
    ∃ tag ar nf idx v h', args = [.imm tag, .word .i32 ar, .word .i32 nf] ∧
      declIdxOfTag ds tag = some idx ∧
      allocClosure h idx ar.toNat (List.replicate nf.toNat (.imm 0)) = some (v, h') ∧ Q v h') ∨
  (fn = "lean_native_rt_closure_set" ∧
    ∃ a i x o h', args = [.ptr a, .word .i32 i, x] ∧ h.lookup? a = some o ∧ o.tag = closureTag ∧
      heapObjSet h a i.toNat x = some h' ∧ Q .unit h') ∨
  (∃ f rest, args = f :: rest ∧ rest ≠ [] ∧ applyShims[rest.length - 1]? = some fn ∧
    closureApplyStep { decls := ds } f rest h Q)

def closureProg (ds : List LNIR0.Decl) : ProgEnv :=
  { decls := ds, extCall := closureRtExtCall ds }

/-- `k2 a b := a` and `id1 a := a`. -/
def k2Decl : LNIR0.Decl :=
  { name := "l_k2", params := [{ id := 0, name := "a", ty := .obj }, { id := 1, name := "b", ty := .obj }]
    retTy := .obj, body := .ret 0 }

def id1Decl : LNIR0.Decl :=
  { name := "l_id1", params := [{ id := 0, name := "a", ty := .obj }], retTy := .obj, body := .ret 0 }

def closureDecls : List LNIR0.Decl := [k2Decl, id1Decl]

theorem closureDecls_resolve :
    declIdxOfTag closureDecls (fnSymTag "l_k2") = some 0 ∧
    declIdxOfTag closureDecls (fnSymTag "l_id1") = some 1 := by
  decide

/-! ## 4. End-to-end `OmniEval` of lowered `.pap` + `.fvar` -/

/-- `let c := k2; let r := c x; return r` (under-application). -/
def underLCNF : Lean.Compiler.LCNF.Decl .impure :=
  impureDecl `under [`x] (letObj `c (.pap `k2 #[]) (letObj `r (.fvar (fvarOf `c) #[.fvar (fvarOf `x)])
    (.return (fvarOf `r))))

def underLowered : LNIR0.Decl :=
  { name := mangleDeclName "" `under, params := [objP 0 `x], retTy := .obj
    body :=
      .letOp 1 .obj (.fnAddr "l_k2") []
        (.letLit 2 (.scalar .i32) (i32Lit 2)
          (.letLit 3 (.scalar .i32) (i32Lit 0)
            (.call 4 .obj "lean_native_rt_alloc_closure" [1, 2, 3]
              (.call 5 .obj "lean_native_rt_apply_1" [4, 0] (.ret 5))))) }

theorem under_lowers_1to1 : lowerImpureDecl underLCNF "" (callees := closureCallees) = .ok underLowered := by
  rfl

/-- `let c := k2 a; let r := c x; return r` (exact saturation). -/
def exactLCNF : Lean.Compiler.LCNF.Decl .impure :=
  impureDecl `exact [`a, `x] (letObj `c (.pap `k2 #[.fvar (fvarOf `a)])
    (letObj `r (.fvar (fvarOf `c) #[.fvar (fvarOf `x)]) (.return (fvarOf `r))))

/-- The lowered `.pap k2 #[a]` followed by `rest`. -/
def papK2Code (rest : Code) : Code :=
  .letOp 2 .obj (.fnAddr "l_k2") []
    (.letLit 3 (.scalar .i32) (i32Lit 2)
      (.letLit 4 (.scalar .i32) (i32Lit 1)
        (.call 5 .obj "lean_native_rt_alloc_closure" [2, 3, 4]
          (.letLit 6 (.scalar .i32) (i32Lit 0)
            (.call 7 .unit "lean_native_rt_closure_set" [5, 6, 0] rest)))))

def exactLowered : LNIR0.Decl :=
  { name := mangleDeclName "" `exact, params := [objP 0 `a, objP 1 `x], retTy := .obj
    body := papK2Code (.call 8 .obj "lean_native_rt_apply_1" [5, 1] (.ret 8)) }

theorem exact_lowers_1to1 : lowerImpureDecl exactLCNF "" (callees := closureCallees) = .ok exactLowered := by
  rfl

/-- `let i := id1; let c := k2 a; let r := i c x; return r` (over-application). -/
def overLCNF : Lean.Compiler.LCNF.Decl .impure :=
  impureDecl `over [`a, `x] (letObj `i (.pap `id1 #[]) (letObj `c (.pap `k2 #[.fvar (fvarOf `a)])
    (letObj `r (.fvar (fvarOf `i) #[.fvar (fvarOf `c), .fvar (fvarOf `x)]) (.return (fvarOf `r)))))

def overLowered : LNIR0.Decl :=
  { name := mangleDeclName "" `over, params := [objP 0 `a, objP 1 `x], retTy := .obj
    body :=
      .letOp 2 .obj (.fnAddr "l_id1") []
        (.letLit 3 (.scalar .i32) (i32Lit 1)
          (.letLit 4 (.scalar .i32) (i32Lit 0)
            (.call 5 .obj "lean_native_rt_alloc_closure" [2, 3, 4]
              (.letOp 6 .obj (.fnAddr "l_k2") []
                (.letLit 7 (.scalar .i32) (i32Lit 2)
                  (.letLit 8 (.scalar .i32) (i32Lit 1)
                    (.call 9 .obj "lean_native_rt_alloc_closure" [6, 7, 8]
                      (.letLit 10 (.scalar .i32) (i32Lit 0)
                        (.call 11 .unit "lean_native_rt_closure_set" [9, 10, 0]
                          (.call 12 .obj "lean_native_rt_apply_2" [5, 9, 1] (.ret 12))))))))))) }

theorem over_lowers_1to1 : lowerImpureDecl overLCNF "" (callees := closureCallees) = .ok overLowered := by
  rfl

/-- Closure cell for `fnIdx` / `arity` with captures `objs`. -/
def clo (fnIdx arity : Nat) (objs : List Val) : HeapObj :=
  { rc := 1, tag := closureTag, objs := objs, scalars := closureScalars fnIdx arity }

/-- After `alloc_closure` for `k2` with one slot; after `closure_set` stores `a`; after the call. -/
def exH1 : Heap := { cells := [(0, clo 0 2 [.imm 0])], nextAddr := 1 }
def exH2 : Heap := { cells := [(0, clo 0 2 [.imm 7])], nextAddr := 1 }
def exH3 : Heap := { cells := [], nextAddr := 1 }

/-- Exact saturation: `k2 7` applied to `9` returns `7` and frees the closure. -/
theorem exact_runs :
    OmniEval (closureProg closureDecls) [(1, .imm 9), (0, .imm 7)] [] {} exactLowered.body
      (fun v h => v = .imm 7 ∧ h = exH3) := by
  show OmniEval _ _ _ _ (papK2Code _) _
  refine OmniEval.letOp (argVals := []) rfl rfl ?_
  refine OmniEval.letLit (OmniEval.letLit ?_)
  refine OmniEval.callExtern (argVals := [.imm (fnSymTag "l_k2"), .word .i32 2#64, .word .i32 1#64])
    (Qmid := fun v h => v = .ptr 0 ∧ h = exH1) rfl rfl
    (Or.inl ⟨rfl, _, _, _, 0, _, _, rfl, closureDecls_resolve.1, rfl, rfl, rfl⟩) ?_
  rintro v hM ⟨rfl, rfl⟩
  refine OmniEval.letLit ?_
  refine OmniEval.callExtern (argVals := [.ptr 0, .word .i32 0#64, .imm 7])
    (Qmid := fun v h => v = .unit ∧ h = exH2) rfl rfl
    (Or.inr (Or.inl ⟨rfl, 0, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩)) ?_
  rintro v hM ⟨rfl, rfl⟩
  refine OmniEval.callExtern (argVals := [.ptr 0, .imm 9])
    (Qmid := fun v h => v = .imm 7 ∧ h = exH3) rfl rfl
    (Or.inr (Or.inr ⟨.ptr 0, [.imm 9], rfl, by simp, rfl, ?_⟩)) ?_
  · refine ⟨by simp, rfl, 0, clo 0 2 [.imm 7], 0, 2, rfl, rfl, ⟨rfl, rfl, by decide, by decide, by decide,
      by decide⟩, Or.inr (Or.inl ⟨rfl, exH2, exH3, k2Decl, [(1, .imm 9), (0, .imm 7)], rfl, ?_, rfl, rfl, rfl,
      OmniEval.ret rfl rfl ⟨rfl, rfl⟩⟩)⟩
    simp [heapRcDec, heapRcDecAux, heapRcDecList, exH2, exH3, clo, Heap.lookup?, Heap.eraseCell]
  · rintro v hM ⟨rfl, rfl⟩
    exact OmniEval.ret rfl rfl ⟨rfl, rfl⟩

def unH1 : Heap := { cells := [(0, clo 0 2 [])], nextAddr := 1 }
def unH2 : Heap := { cells := [(1, clo 0 2 [.imm 9])], nextAddr := 2 }

/-- Under-application: `k2` applied to `9` frees the empty closure and returns a new closure capturing `9`. -/
theorem under_runs :
    OmniEval (closureProg closureDecls) [(0, .imm 9)] [] {} underLowered.body
      (fun v h => v = .ptr 1 ∧ h = unH2) := by
  refine OmniEval.letOp (argVals := []) rfl rfl ?_
  refine OmniEval.letLit (OmniEval.letLit ?_)
  refine OmniEval.callExtern (argVals := [.imm (fnSymTag "l_k2"), .word .i32 2#64, .word .i32 0#64])
    (Qmid := fun v h => v = .ptr 0 ∧ h = unH1) rfl rfl
    (Or.inl ⟨rfl, _, _, _, 0, _, _, rfl, closureDecls_resolve.1, rfl, rfl, rfl⟩) ?_
  rintro v hM ⟨rfl, rfl⟩
  refine OmniEval.callExtern (argVals := [.ptr 0, .imm 9])
    (Qmid := fun v h => v = .ptr 1 ∧ h = unH2) rfl rfl
    (Or.inr (Or.inr ⟨.ptr 0, [.imm 9], rfl, by simp, rfl, ?_⟩)) ?_
  · refine ⟨by simp, rfl, 0, clo 0 2 [], 0, 2, rfl, rfl, ⟨rfl, rfl, by decide, by decide, by decide,
      by decide⟩, Or.inl ⟨by decide, unH1, { cells := [], nextAddr := 1 }, .ptr 1, unH2, rfl, ?_, rfl, rfl, rfl⟩⟩
    simp [heapRcDec, heapRcDecAux, heapRcDecList, unH1, clo, Heap.lookup?, Heap.eraseCell]
  · rintro v hM ⟨rfl, rfl⟩
    exact OmniEval.ret rfl rfl ⟨rfl, rfl⟩

/-- Over-application heaps: `id1` closure at 0, `k2 7` closure at 1. -/
def ovH1 : Heap := { cells := [(0, clo 1 1 [])], nextAddr := 1 }
def ovH2 : Heap := { cells := [(1, clo 0 2 [.imm 0]), (0, clo 1 1 [])], nextAddr := 2 }
def ovH3 : Heap := { cells := [(1, clo 0 2 [.imm 7]), (0, clo 1 1 [])], nextAddr := 2 }
def ovH4 : Heap := { cells := [(1, clo 0 2 [.imm 7])], nextAddr := 2 }
def ovH5 : Heap := { cells := [], nextAddr := 2 }

/-- Over-application: `id1` applied to `(k2 7, 9)` saturates on `k2 7`, then applies it to `9`. -/
theorem over_runs :
    OmniEval (closureProg closureDecls) [(1, .imm 9), (0, .imm 7)] [] {} overLowered.body
      (fun v h => v = .imm 7 ∧ h = ovH5) := by
  refine OmniEval.letOp (argVals := []) rfl rfl ?_
  refine OmniEval.letLit (OmniEval.letLit ?_)
  refine OmniEval.callExtern (argVals := [.imm (fnSymTag "l_id1"), .word .i32 1#64, .word .i32 0#64])
    (Qmid := fun v h => v = .ptr 0 ∧ h = ovH1) rfl rfl
    (Or.inl ⟨rfl, _, _, _, 1, _, _, rfl, closureDecls_resolve.2, rfl, rfl, rfl⟩) ?_
  rintro v hM ⟨rfl, rfl⟩
  refine OmniEval.letOp (argVals := []) rfl rfl ?_
  refine OmniEval.letLit (OmniEval.letLit ?_)
  refine OmniEval.callExtern (argVals := [.imm (fnSymTag "l_k2"), .word .i32 2#64, .word .i32 1#64])
    (Qmid := fun v h => v = .ptr 1 ∧ h = ovH2) rfl rfl
    (Or.inl ⟨rfl, _, _, _, 0, _, _, rfl, closureDecls_resolve.1, rfl, rfl, rfl⟩) ?_
  rintro v hM ⟨rfl, rfl⟩
  refine OmniEval.letLit ?_
  refine OmniEval.callExtern (argVals := [.ptr 1, .word .i32 0#64, .imm 7])
    (Qmid := fun v h => v = .unit ∧ h = ovH3) rfl rfl
    (Or.inr (Or.inl ⟨rfl, 1, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩)) ?_
  rintro v hM ⟨rfl, rfl⟩
  have hFirst : ClosureApplySpec { decls := closureDecls } (.ptr 0) [.ptr 1] ovH3
      (fun v h => v = .ptr 1 ∧ h = ovH4) := by
    refine .exact (hInc := ovH3) (hDec := ovH4) (d := id1Decl) (calleeEnv := [(0, .ptr 1)])
      (by simp) (by decide) rfl rfl ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ rfl rfl ?_ rfl rfl rfl
      (OmniEval.ret rfl (by decide) ⟨rfl, rfl⟩)
    simp [heapRcDec, heapRcDecAux, heapRcDecList, ovH3, ovH4, clo, Heap.lookup?, Heap.eraseCell]
  have hRest : ClosureApplySpec { decls := closureDecls } (.ptr 1) [.imm 9] ovH4
      (fun v h => v = .imm 7 ∧ h = ovH5) := by
    refine .exact (hInc := ovH4) (hDec := ovH5) (d := k2Decl) (calleeEnv := [(1, .imm 9), (0, .imm 7)])
      (by simp) rfl rfl rfl ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ rfl rfl ?_ rfl rfl rfl
      (OmniEval.ret rfl rfl ⟨rfl, rfl⟩)
    simp [heapRcDec, heapRcDecAux, heapRcDecList, ovH4, ovH5, clo, Heap.lookup?, Heap.eraseCell]
  refine OmniEval.callExtern (argVals := [.ptr 0, .ptr 1, .imm 9])
    (Qmid := fun v h => v = .imm 7 ∧ h = ovH5) rfl rfl
    (Or.inr (Or.inr ⟨.ptr 0, [.ptr 1, .imm 9], rfl, by simp, rfl,
      (closureApplyStep_contract _ _ _ _ _).2
        (.over (a := 0) (o := clo 1 1 []) (fnIdx := 1) (arity := 1)
          (Qmid := fun v h => v = .ptr 1 ∧ h = ovH4)
          (by simp) (by decide) rfl rfl ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide)
          hFirst (fun v h ⟨hv, hh⟩ => by subst hv hh; exact hRest))⟩)) ?_
  rintro v hM ⟨rfl, rfl⟩
  exact OmniEval.ret rfl rfl ⟨rfl, rfl⟩

/-! ## 5. Lowered-IR mutant: the capture store is dropped -/

/-- The lowered `.pap k2 #[a]` + `.fvar c #[x]` without `lean_native_rt_closure_set`: the capture slot
keeps its placeholder. -/
def droppedSetBody : Code :=
  .letOp 2 .obj (.fnAddr "l_k2") []
    (.letLit 3 (.scalar .i32) (i32Lit 2)
      (.letLit 4 (.scalar .i32) (i32Lit 1)
        (.call 5 .obj "lean_native_rt_alloc_closure" [2, 3, 4]
          (.letLit 6 (.scalar .i32) (i32Lit 0)
            (.call 8 .obj "lean_native_rt_apply_1" [5, 1] (.ret 8))))))

def exactAdmitted (roots : List Addr) (env : VarEnv) (h : Heap) : Prop :=
  roots = [] ∧ env = [(1, .imm 9), (0, .imm 7)] ∧ h = {}

/-- The caller observes the captured `a = 7`. -/
def exactObs (v : Val) (h : Heap) : Prop :=
  observe [] v h = observe [] (.imm 7) {}

theorem exactObs_closed : ObsClosed [] exactObs :=
  fun _ _ _ _ hEq hQ => hEq.symm.trans hQ

theorem omniEval_letOp_inv {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap} {dst : VarId}
    {ty : LNIRType} {op : PrimOp} {args : List VarId} {vs : List Val} {v : Val} {k : Code}
    {Q : Val → Heap → Prop}
    (hEval : OmniEval prog env jps h (.letOp dst ty op args k) Q)
    (hA : args.mapM env.lookup? = some vs) (hOp : evalPrimOp op vs h = some v) :
    OmniEval prog (env.bind dst v) jps h k Q := by
  cases hEval with
  | letOp hA' hOp' hk =>
    rw [hA] at hA'; cases hA'
    rw [hOp] at hOp'; cases hOp'
    exact hk

theorem omniEval_callExtern_inv {prog : ProgEnv} {env : VarEnv} {jps : JPEnv} {h : Heap} {dst : VarId}
    {ty : LNIRType} {fn : String} {args : List VarId} {vs : List Val} {k : Code} {Q : Val → Heap → Prop}
    (hEval : OmniEval prog env jps h (.call dst ty fn args k) Q)
    (hA : args.mapM env.lookup? = some vs) (hF : prog.decls.find? (·.name == fn) = none) :
    ∃ Qmid, prog.extCall fn vs h Qmid ∧ ∀ v hMid, Qmid v hMid → OmniEval prog (env.bind dst v) jps hMid k Q := by
  cases hEval with
  | callInternal _ hF' => rw [hF] at hF'; cases hF'
  | callExtern hA' _ hExt hK =>
    rw [hA] at hA'; cases hA'
    exact ⟨_, hExt, hK⟩

theorem not_applyShim {fn : String} (hfn : fn ∉ applyShims) (i : Nat) : applyShims[i]? ≠ some fn :=
  fun h => hfn (List.mem_of_getElem? h)

theorem exactLowered_obs :
    OmniEval (closureProg closureDecls) [(1, .imm 9), (0, .imm 7)] [] {} exactLowered.body exactObs :=
  OmniEval.mono exact_runs fun v h ⟨hv, _⟩ => by
    subst hv; simp [exactObs, observe, denote, denoteAux]

/-- Dropping the capture store changes the observed result: the lowered `.pap` does not refine to it. -/
theorem droppedSet_not_refines :
    ¬ RefinesOn (closureProg closureDecls) (closureProg closureDecls) exactAdmitted
      exactLowered.body droppedSetBody := by
  intro hRef
  have hMut := hRef [] _ {} exactObs ⟨rfl, rfl, rfl⟩ exactObs_closed exactLowered_obs
  unfold droppedSetBody at hMut
  have h1 := omniEval_letLit_inv (omniEval_letLit_inv
    (omniEval_letOp_inv (vs := []) (v := .imm (fnSymTag "l_k2")) hMut rfl rfl))
  obtain ⟨Qa, hExtA, hKA⟩ := omniEval_callExtern_inv
    (vs := [.imm (fnSymTag "l_k2"), .word .i32 2#64, .word .i32 1#64]) h1 rfl rfl
  rcases hExtA with ⟨_, tag, ar, nf, idx, v, h', hargs, hidx, hal, hq⟩ | ⟨hfn, _⟩ | ⟨_, rest, _, _, hshim, _⟩
  · simp only [List.cons.injEq, Val.imm.injEq, Val.word.injEq, true_and, and_true] at hargs
    obtain ⟨rfl, rfl, rfl⟩ := hargs
    rw [closureDecls_resolve.1] at hidx; cases hidx
    rw [show allocClosure {} 0 (2#64 : BitVec 64).toNat (List.replicate (1#64 : BitVec 64).toNat (.imm 0)) =
      some (.ptr 0, exH1) from rfl] at hal
    cases hal
    have h2 := omniEval_letLit_inv (hKA _ _ hq)
    obtain ⟨Qp, hExtP, hKP⟩ := omniEval_callExtern_inv (vs := [.ptr 0, .imm 9]) h2 rfl rfl
    rcases hExtP with ⟨hfn, _⟩ | ⟨hfn, _⟩ | ⟨f, rest, hargs2, _, _, hStep⟩
    · exact absurd hfn (by decide)
    · exact absurd hfn (by decide)
    · simp only [List.cons.injEq] at hargs2
      obtain ⟨rfl, rfl⟩ := hargs2
      obtain ⟨_, _, a, o, fi, ari, hcl, hl, ho, hb⟩ := hStep
      cases hcl
      rw [show exH1.lookup? 0 = some (clo 0 2 [.imm 0]) from rfl] at hl
      cases hl
      obtain ⟨rfl, rfl⟩ := closureObj_header_unique ho
        (show closureObj (clo 0 2 [.imm 0]) 0 2 from ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩)
      rcases hb with ⟨hlt, _⟩ | ⟨_, hInc, hDec, d, cenv, _, _, hD, _, hB, hE⟩ | ⟨hgt, _⟩
      · exact absurd hlt (by decide)
      · rw [show (closureDecls)[0]? = some k2Decl from rfl] at hD
        cases hD
        cases Option.some.inj (hB.symm.trans (show bindParamList k2Decl.params
          ((clo 0 2 [.imm 0]).objs ++ [.imm 9]) [] = some [(1, .imm 9), (0, .imm 0)] from rfl))
        have hQp := omniEval_ret_inv (v := .imm 0) hE rfl
        have hObs := omniEval_ret_inv (v := .imm 0) (hKP _ _ hQp) rfl
        simp [exactObs, observe, denote, denoteAux] at hObs
      · exact absurd hgt (by decide)
  · exact absurd hfn (by decide)
  · exact absurd hshim (not_applyShim (by decide) _)

end LeanNative.Proofs.Wave1Closure
