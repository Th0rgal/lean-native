import LeanNative.Proofs.Ingest.IngestSoundFinal
import LeanNative.Proofs.Ingest.IngestUnfoldCexDefault

/-!
# Track C (stream C4): world tokens — why `progSimFrag` keeps its world-token clauses

Two checked counterexamples against `ingest_sound_final` (every hypothesis except `progSimFrag` holds, the
conclusion fails):

1. **A world-token declaration parameter** (`CexWorld.refutesParam`).
   ```
   def main (t : lcVoid) : Obj := let y := ◾; return y
   ```
   `InputsConform` asks for one argument per LCNF parameter (`.unit` for `t`), ingest drops `t` from the
   `LNIR0` signature (`dN.params = []`), so `bindParamList dN.params [.unit] []` is `none`. `ingest_sound`'s
   conclusion passes the LCNF argument list unchanged, so no world-token declaration parameter can be admitted
   without changing the statement (a world variant would bind `eraseWorld d.params args`).

2. **A non-world argument at a world parameter** (`CexWorld.refutesCall`).
   ```
   def f (t : lcVoid) (x : Obj) : Obj := return x
   def main (y : Obj) : Obj := let r := f y y; return r
   ```
   C1's original `argsFit` let a world parameter accept an argument of any class (`c == .void || a == c`), so
   the program was in `ProgInFragment`. LCNF binds `t := unit`, `x := y` and returns `y`; ingest strips world
   arguments by the *argument's* class (none here) and drops `t` from `f`'s signature, so the `LNIR0` call
   `l_f [y, y]` meets one parameter and is stuck: `CallWorldMatch` fails (`CexWorld.callWorldMatch_fails`).
   **Round 7:** `argsFit` now also demands "argument is a world token iff its parameter is one" (`argsFitW`'s
   clause), so `ProgInFragment` itself rejects this program (`CexWorld.c_progFrag_rejected`), and
   `CallWorldMatch` follows from the checked call-site clause (`CexWorld.callWorldMatch_of_localCall`).
-/

namespace LeanNative.Proofs.Ingest.CexWorld

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

def ft : FVarId := ⟨`t⟩
def fx : FVarId := ⟨`x⟩
def fy : FVarId := ⟨`y⟩
def fr : FVarId := ⟨`r⟩
def tObj : Lean.Expr := .const `Obj []
def tVoid : Lean.Expr := .const ``lcVoid []
def pT : Lean.Compiler.LCNF.Param .impure := ⟨ft, `t, tVoid, false⟩
def pX : Lean.Compiler.LCNF.Param .impure := ⟨fx, `x, tObj, false⟩
def pY : Lean.Compiler.LCNF.Param .impure := ⟨fy, `y, tObj, false⟩

/-- The runtime-shim symbols `ShimAgree.ext` keeps free of declarations. -/
def shimNames : List String :=
  ["lean_native_rt_ctor_set", "lean_native_rt_ctor_set_usize", "lean_native_rt_ctor_set_tag",
   "lean_native_rt_ctor_set_uint8", "lean_native_rt_ctor_set_uint16", "lean_native_rt_ctor_set_uint32",
   "lean_native_rt_ctor_set_uint64"]

theorem shimAgree_true (ds : List LNIR0.Decl) (hds : ∀ d ∈ ds, d.name ∉ shimNames) :
    ShimAgree { decls := ds, extCall := fun _ _ _ _ => True } := by
  refine ⟨?_, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩
  intro s hs
  have hpre : s ∈ shimNames := by
    rcases hs with rfl | rfl | rfl | ⟨ty, sw, hsh⟩
    · simp [shimNames]
    · simp [shimNames]
    · simp [shimNames]
    · unfold ssetShim? at hsh
      cases hc : classifyImpureType? ty with
      | error e => simp [hc, bind, Except.bind] at hsh
      | ok t =>
        simp only [hc, bind, Except.bind] at hsh
        split at hsh <;> simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at hsh <;>
          (obtain ⟨rfl, -⟩ := hsh; simp [shimNames])
  rw [List.find?_eq_none]
  intro d hd he
  have : d.name = s := beq_iff_eq.1 he
  exact hds d hd (this ▸ hpre)

/-! ## 1. A world-token declaration parameter -/

def codeW : Lean.Compiler.LCNF.Code .impure := .let ⟨fy, `y, tObj, .erased⟩ (.return fy)

def declW : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .forallE `t tVoid tObj .default,
    params := #[pT], safe := true, value := .code codeW, inlineAttr? := none }

def dNW : LNIR0.Decl :=
  { name := mangleDeclName "" `main, params := [], retTy := .obj,
    body := .letLit 0 .unit .unit (.letLit 1 .obj (.imm 0) (.ret 1)), recursive := false }

def lpW : LProg := { decls := [declW], extCall := fun _ _ _ _ => False }
def progNW : ProgEnv := { decls := [dNW], extCall := fun _ _ _ _ => True }

theorem w_lower : lowerImpureDecl declW "" 16384 [] = .ok dNW := by rfl

theorem w_ingest : ingestDecls "" [] lpW.decls = .ok progNW.decls := by
  simp only [ingestDecls, lpW, progNW]
  have hf : [declW].filter (fun d => !d.params.isEmpty) = [declW] := rfl
  rw [hf, List.mapM_cons, w_lower]; rfl

theorem w_progFrag : ProgInFragment lpW [] = true := by decide

theorem w_progSimFrag_rejected : progSimFrag lpW [] = false := by decide

/-- Every hypothesis of `ingest_sound_final` but `progSimFrag` holds, and its conclusion fails. -/
theorem refutesParam :
    ProgInFragment lpW [] = true ∧ ExtResultsConform [] lpW.extCall ∧
    OracleAgree [] lpW.extCall progNW.extCall ∧ ShimAgree progNW ∧
    ingestDecls "" [] lpW.decls = .ok progNW.decls ∧ MangleInjective "" (lpW.decls.map (·.name)) [] = true ∧
    declW ∈ lpW.decls ∧ lowerImpureDecl declW "" 16384 [] = .ok dNW ∧ declW.value = .code codeW ∧
    InputsConform declW [.unit] {} ∧ bindL? declW.params.toList [.unit] [] = some [(ft, .unit)] ∧
    LCNFEval lpW [(ft, .unit)] [] {} codeW (fun v _ => v = .imm 0) ∧
    progSimFrag lpW [] = false ∧
    ¬ ∃ envN, bindParamList dNW.params [.unit] [] = some envN ∧
      OmniEval progNW envN [] {} dNW.body (fun v _ => v = .imm 0) := by
  refine ⟨w_progFrag, fun _ _ ht => by simp [tabled] at ht, ?_, shimAgree_true _ (by decide +kernel), w_ingest,
    by decide, List.mem_singleton_self _, w_lower, rfl, ⟨by decide, rfl⟩, by rfl, ?_, w_progSimFrag_rejected, ?_⟩
  · refine ⟨fun f info hf => by simp at hf, ?_, ?_, ?_, ?_⟩ <;> (intros; intro Q _; trivial)
  · exact .erased rfl (.ret (by rfl) rfl rfl)
  · rintro ⟨envN, hb, -⟩
    simp [dNW, bindParamList] at hb

/-! ## 2. A non-world argument at a world parameter -/

def declF : Lean.Compiler.LCNF.Decl .impure :=
  { name := `f, levelParams := [], type := .forallE `t tVoid (.forallE `x tObj tObj .default) .default,
    params := #[pT, pX], safe := true, value := .code (.return fx), inlineAttr? := none }

def codeG : Lean.Compiler.LCNF.Code .impure :=
  .let ⟨fr, `r, tObj, .fap `f #[.fvar fy, .fvar fy]⟩ (.return fr)

def declG : Lean.Compiler.LCNF.Decl .impure :=
  { name := `main, levelParams := [], type := .forallE `y tObj tObj .default,
    params := #[pY], safe := true, value := .code codeG, inlineAttr? := none }

def dNF : LNIR0.Decl :=
  { name := mangleDeclName "" `f, params := [{ id := 1, name := (`x : Lean.Name).toString, ty := .obj, borrow := false }], retTy := .obj,
    body := .letLit 0 .unit .unit (.ret 1), recursive := false }

def dNG : LNIR0.Decl :=
  { name := mangleDeclName "" `main, params := [{ id := 0, name := (`y : Lean.Name).toString, ty := .obj, borrow := false }], retTy := .obj,
    body := .call 1 .obj (mangleDeclName "" `f) [0, 0] (.ret 1), recursive := false }

def lpC : LProg := { decls := [declF, declG], extCall := fun _ _ _ _ => False }
def progNC : ProgEnv := { decls := [dNF, dNG], extCall := fun _ _ _ _ => True }

theorem f_lower : lowerImpureDecl declF "" 16384 [] = .ok dNF := by rfl
theorem g_lower : lowerImpureDecl declG "" 16384 [] = .ok dNG := by rfl

theorem c_ingest : ingestDecls "" [] lpC.decls = .ok progNC.decls := by
  simp only [ingestDecls, lpC, progNC]
  have hf : [declF, declG].filter (fun d => !d.params.isEmpty) = [declF, declG] := rfl
  rw [hf, List.mapM_cons, f_lower, List.mapM_cons, g_lower]; rfl

/-- Round 7: the strengthened `argsFit` makes `ProgInFragment` reject the call program. -/
theorem c_progFrag_rejected : ProgInFragment lpC [] = false := by decide

theorem c_progSimFrag_rejected : progSimFrag lpC [] = false := by decide

/-- The context in which ingest lowers `g`'s body (after binding `y`). -/
def ctxG : IngestCtx := (({ pkgPfx := "", callees := [] } : IngestCtx).allocVar fy .obj).2

/-- C2's `CallWorldMatch` fails at `g`'s call (which the old `argsFit` accepted). -/
theorem callWorldMatch_fails : ¬ CallWorldMatch ctxG [.fvar fy, .fvar fy] declF.params.toList := by
  unfold CallWorldMatch; decide

theorem g_omni_stuck (env : VarEnv) (h : Heap) (Q : Val → Heap → Prop) (v : Val)
    (henv : env.lookup? 0 = some v) : ¬ OmniEval progNC env [] h dNG.body Q := by
  intro hE
  cases hE with
  | callInternal hargs hfn hbind _ _ =>
    simp only [List.mapM_cons, List.mapM_nil, henv] at hargs
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hargs
    subst hargs
    have : (progNC.decls.find? (·.name == mangleDeclName "" `f)) = some dNF :=
      List.find?_cons_of_pos (by simp [dNF])
    rw [this] at hfn; cases hfn
    simp [dNF, bindParamList] at hbind
  | callExtern _ hno _ _ =>
    have : (progNC.decls.find? (·.name == mangleDeclName "" `f)) = some dNF :=
      List.find?_cons_of_pos (by simp [dNF])
    rw [hno] at this; cases this

/-- Every hypothesis of `ingest_sound_final` but `ProgInFragment` and `progSimFrag` holds for `g` (named
    `main`), and its conclusion fails; since round 7 `ProgInFragment` rejects the program itself (first conjunct),
    so the strengthened `argsFit` clause is necessary. (Before round 7 `ProgInFragment lpC [] = true`.) `MangleInjective "" [`f, `main] []` also holds (`"l_f"` vs `"_lean_main"`, by `#eval`) but is not
    kernel-decidable (`Name.mangleAux` is opaque), so it is left out of the conjunction; the failure does not use it. -/
theorem refutesCall (h : Heap) :
    ProgInFragment lpC [] = false ∧ ExtResultsConform [] lpC.extCall ∧
    OracleAgree [] lpC.extCall progNC.extCall ∧ ShimAgree progNC ∧
    ingestDecls "" [] lpC.decls = .ok progNC.decls ∧
    declG ∈ lpC.decls ∧ lowerImpureDecl declG "" 16384 [] = .ok dNG ∧ declG.value = .code codeG ∧
    InputsConform declG [.imm 7] {} ∧ bindL? declG.params.toList [.imm 7] [] = some [(fy, .imm 7)] ∧
    LCNFEval lpC [(fy, .imm 7)] [] h codeG (fun v _ => v = .imm 7) ∧
    progSimFrag lpC [] = false ∧
    ¬ ∃ envN, bindParamList dNG.params [.imm 7] [] = some envN ∧
      OmniEval progNC envN [] h dNG.body (fun v _ => v = .imm 7) := by
  refine ⟨c_progFrag_rejected, fun _ _ ht => by simp [tabled] at ht, ?_, shimAgree_true _ (by decide +kernel), c_ingest,
    by simp [lpC], g_lower, rfl, ⟨by decide, rfl⟩, by rfl, ?_, c_progSimFrag_rejected, ?_⟩
  · refine ⟨fun f info hf => by simp at hf, ?_, ?_, ?_, ?_⟩ <;> (intros; intro Q _; trivial)
  · refine .fapLocal (dd := declF) (body := .return fx) (vs := [.imm 7, .imm 7])
      (ρ' := [(fx, .imm 7), (ft, .unit)]) (Qmid := fun v _ => v = .imm 7) rfl (by rfl) ?_ (by rfl) rfl (by rfl)
      (.ret (by rfl) rfl rfl) ?_
    · intro ws; rfl
    · intro v hMid hv; subst hv
      exact .ret (by rfl) rfl rfl
  · rintro ⟨envN, hb, hE⟩
    simp only [dNG, bindParamList, Option.some.injEq] at hb
    subst hb
    exact g_omni_stuck _ h _ (.imm 7) rfl hE

/-! ## 3. The checked call-site clause that does give `CallWorldMatch`

`argsFitW` is C1's original `argsFit` plus "an argument is a world token iff its parameter is a world parameter"
(the clause `CexWorld.refutesCall` shows the original lacked). Under the typed context link `CtxTyped` it yields
C2's `CallWorldMatch`. Round 7: `argsFit` (hence `declCallsOK`) now *is* `argsFitW` (`argsFit_eq_argsFitW`). -/

def argsFitW : List (Option TCls) → List TCls → Bool
  | [], [] => true
  | some a :: as, c :: cs => (c == .void) == (a == .void) && (c == .void || a == c) && argsFitW as cs
  | _, _ => false

theorem argsFitW_fit : ∀ (as : List (Option TCls)) (cs : List TCls), argsFitW as cs = true → argsFit as cs = true
  | [], [], _ => rfl
  | some a :: as, c :: cs, h => by
    simp only [argsFitW, Bool.and_eq_true] at h
    simp only [argsFit, Bool.and_eq_true]
    exact ⟨h.1, argsFitW_fit as cs h.2⟩
  | none :: _, _ :: _, h => by simp [argsFitW] at h
  | [], _ :: _, h => by simp [argsFitW] at h
  | _ :: _, [], h => by simp [argsFitW] at h

theorem isWorldParam_of_cls {p : Lean.Compiler.LCNF.Param .impure} {c : TCls} (h : tclsOf? p.type = some c) :
    isWorldParam p = (c == .void) := by
  obtain ⟨t, ht, hc⟩ := classify_of_tclsOf h
  subst hc
  unfold isWorldParam
  rw [ht]
  cases t <;> rfl

theorem world_iff (t : LNIRType) (c : TCls) (h : ((c == .void) == (lnirCls t == .void)) = true) :
    (t == .unit) = (c == .void) := by
  cases t <;> cases c <;> first | rfl | (simp [lnirCls] at h) | (revert h; decide)

theorem world_erased {ctx : IngestCtx} (c : TCls) (h : ((c == .void) == (TCls.obj == .void)) = true) :
    argWorld ctx .erased = (c == .void) := by
  cases c <;> simp_all [argWorld]

theorem callWorldMatch_of_fitW {ctx : IngestCtx} {Γ : TEnv} (hT : CtxTyped ctx Γ) :
    ∀ (args : List (Lean.Compiler.LCNF.Arg .impure)) (ps : List (Lean.Compiler.LCNF.Param .impure))
      (cs : List TCls), paramCls? ps = some cs → argsFitW (args.map (argCls Γ)) cs = true →
      CallWorldMatch ctx args ps
  | [], [], _, _, _ => rfl
  | a :: as, p :: ps, cs, hp, hf => by
    simp only [paramCls?, List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hp
    obtain ⟨c, hc, cs', hcs', rfl⟩ := hp
    simp only [List.map_cons] at hf
    have ih := callWorldMatch_of_fitW hT as ps cs' hcs'
    unfold CallWorldMatch at ih ⊢
    simp only [List.map_cons, List.cons.injEq]
    cases a with
    | fvar fv =>
      rcases hcl : Γ.cls fv with _ | a'
      · simp [argCls, hcl, argsFitW] at hf
      · simp only [argCls, hcl, argsFitW, Bool.and_eq_true] at hf
        obtain ⟨vid, t, hl, ht⟩ := hT fv a' hcl
        refine ⟨?_, ih hf.2⟩
        rw [isWorldParam_of_cls hc]
        simp only [argWorld, hl]
        subst ht
        exact world_iff t c hf.1.1
    | erased =>
      simp only [argCls, argsFitW, Bool.and_eq_true] at hf
      refine ⟨?_, ih hf.2⟩
      rw [isWorldParam_of_cls hc]
      exact world_erased c hf.1.1
    | type e _ => simp [argCls, argsFitW] at hf
  | [], _ :: _, cs, hp, hf => by
    simp only [paramCls?, List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hp
    obtain ⟨c, -, cs', -, rfl⟩ := hp
    simp [argsFitW] at hf
  | _ :: _, [], cs, hp, hf => by
    simp only [paramCls?, List.mapM_nil, Option.pure_def, Option.some.injEq] at hp
    subst hp
    simp [argsFitW] at hf

/-- `argsFitW` rejects the call of `CexWorld.refutesCall`, and (round 7) so does `argsFit`. -/
theorem argsFitW_rejects :
    argsFitW ([Lean.Compiler.LCNF.Arg.fvar fy, .fvar fy].map (argCls [(fy, .obj)])) [.void, .obj] = false ∧
    argsFit ([Lean.Compiler.LCNF.Arg.fvar fy, .fvar fy].map (argCls [(fy, .obj)])) [.void, .obj] = false := by
  constructor <;> rfl

/-- Round 7: the fragment's `argsFit` coincides with `argsFitW`. -/
theorem argsFit_eq_argsFitW : ∀ (as : List (Option TCls)) (cs : List TCls), argsFit as cs = argsFitW as cs
  | [], [] => rfl
  | some a :: as, c :: cs => by simp only [argsFit, argsFitW, argsFit_eq_argsFitW as cs]
  | none :: _, _ :: _ => rfl
  | [], _ :: _ => rfl
  | some _ :: _, [] => rfl
  | none :: _, [] => rfl

/-- Round 7: C2's `CallWorldMatch` at every untabled local call accepted by `declCallsOK` (via `callOK_local`),
    under the typed context link. -/
theorem callWorldMatch_of_localCall {decls callees Γ dc fn args dd} {ctx : IngestCtx} (hT : CtxTyped ctx Γ)
    (h : callOK decls callees Γ dc fn args = true) (hp : matchScalarPrimOp? fn = none)
    (hf : findLocalIn decls fn = some dd) : CallWorldMatch ctx args.toList dd.params.toList := by
  obtain ⟨cs, _, hc, _, hfit, _⟩ := callOK_local h hp hf
  exact callWorldMatch_of_fitW hT _ _ cs hc (by rw [← argsFit_eq_argsFitW]; exact hfit)

/-- `progSimFrag` rejects `CexDefault`'s program (two `default`s), checked by `decide`. -/
theorem default_progSimFrag_rejected : progSimFrag CexDefault.lpD [] = false := by decide

end LeanNative.Proofs.Ingest.CexWorld
