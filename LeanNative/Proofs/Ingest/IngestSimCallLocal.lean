import LeanNative.Proofs.Ingest.IngestSimCall

/-!
# Track C (stream C2): `fapLocal` (calls of local declarations)

Ingest lowers a call of a local declaration `dd` (with parameters) either to a call of its mangled name
(untabled route, `stripWorldArgs` drops the world-token arguments) or, when the callee table lists it,
to a call of its `CalleeInfo` symbol on `keepArgs info.keep` (tabled route). Either way `OmniEval.callInternal`
finds `dd`'s lowering, binds the kept parameters, runs the lowered body (the `CallSim` IH for the
callee-body premise, transported through the world prefix by `decl_entry_world'`), and continues.

Extra hypotheses, each the smallest that makes the case true:
* `hns : ∀ m, matchRuntimeShimFap? fn m = none` (untabled route). Counterexample without it: a local
  `Nat.add` with two parameters is `calleeCoveredB` but ingest lowers its call to the runtime shim
  `lean_native_rt_nat_add`, which `OracleAgree` leaves free (`shimName_local_covered`).
* `CallWorldMatch ctx args dd.params` (untabled route): argument `i` is a world token in ingest's table
  iff parameter `i` is a world parameter. Ingest strips by the *argument's* class and `bindParamList`
  binds by the *parameter's*; a world token passed to an object parameter (or the reverse) desynchronises
  them. This is the call-site class check C1 plans in `ProgInFragment`.
* Tabled route: C4's `localTabledOK dd info` (from `calleeCoveredB`) and `MangleInjective` make the table
  entry call `dd`'s own mangled symbol on the non-`lcVoid` parameters (`tabledLocal_callSym`).
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

/-- Ingest's world-token class of a call argument. -/
def argWorld (ctx : IngestCtx) : Lean.Compiler.LCNF.Arg .impure → Bool
  | .fvar fv => match ctx.lookupVar? fv with
    | some (_, ty) => ty == .unit
    | none => false
  | _ => false

/-- Drop the entries whose flag is `true` (truncating like `eraseWorld`/`keepVals`). -/
def dropFlags {α : Type} : List Bool → List α → List α
  | f :: fs, a :: as => if f then dropFlags fs as else a :: dropFlags fs as
  | _, _ => []

/-- Call-site world discipline: world-token arguments exactly at world parameters. -/
def CallWorldMatch (ctx : IngestCtx) (args : List (Lean.Compiler.LCNF.Arg .impure))
    (ps : List (Lean.Compiler.LCNF.Param .impure)) : Prop :=
  args.map (argWorld ctx) = ps.map isWorldParam

theorem eraseWorld_eq_dropFlags : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (vs : List Val),
    eraseWorld ps vs = dropFlags (ps.map isWorldParam) vs
  | [], vs => by cases vs <;> rfl
  | _ :: _, [] => rfl
  | p :: ps, v :: vs => by
    simp only [eraseWorld, List.map_cons, dropFlags, eraseWorld_eq_dropFlags ps vs]

/-- `localTabledOK`'s keep mask (`!p.type.isVoid`) keeps exactly what `eraseWorld` keeps. -/
theorem keepVals_eq_eraseWorld : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (vs : List Val),
    keepVals (ps.map (fun p => !p.type.isVoid)) vs = eraseWorld ps vs
  | [], vs => by cases vs <;> rfl
  | _ :: _, [] => by simp [keepVals, eraseWorld]
  | p :: ps, v :: vs => by
    have hw := isWorldParam_eq_isVoid p
    cases hp : isWorldParam p <;> rw [hp] at hw <;>
      simp [keepVals, eraseWorld, hp, ← hw, keepVals_eq_eraseWorld ps vs]

theorem mapM_dropFlags {α β : Type} {f : α → Option β} :
    ∀ (fl : List Bool) (ids : List α) (vs : List β), ids.mapM f = some vs →
      (dropFlags fl ids).mapM f = some (dropFlags fl vs)
  | [], ids, vs, _ => by cases ids <;> cases vs <;> rfl
  | _ :: _, [], vs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | b :: fl, i :: is, vs, h => by
    obtain ⟨w, ws, h1, h2, rfl⟩ := c2_mapM_cons_some h
    cases b
    · exact c2_mapM_cons_of h1 (mapM_dropFlags fl is ws h2)
    · exact mapM_dropFlags fl is ws h2

theorem eq_of_map_nodup {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, hn, x, y, hx, hy, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd (he ▸ List.mem_map_of_mem hy') hn.1
    · exact absurd (he.symm ▸ List.mem_map_of_mem hx') hn.1
    · exact eq_of_map_nodup hn.2 hx' hy' he

theorem strip_cons (c : IngestCtx) (x : VarId) (xs : List VarId) :
    stripWorldArgs c (x :: xs) =
      if (c.vars.any fun (_, id, ty) => id == x && ty == .unit) then stripWorldArgs c xs
      else x :: stripWorldArgs c xs := by
  unfold stripWorldArgs
  rw [List.filter_cons]
  cases (c.vars.any fun (_, id, ty) => id == x && ty == .unit) <;> rfl

theorem any_unit_lookup {c : IngestCtx} {fv : FVarId} {vid : VarId} {ty : LNIRType}
    (hl : c.lookupVar? fv = some (vid, ty)) (hn : (c.vars.map (·.2.1)).Nodup) :
    (c.vars.any fun (_, id, ty) => id == vid && ty == .unit) = (ty == .unit) := by
  have hmem := lookupVar_mem hl
  cases hb : (ty == LNIRType.unit)
  · rw [List.any_eq_false]
    rintro ⟨a, b, t⟩ hm' h'
    simp only [Bool.and_eq_true, Nat.beq_eq_true_eq] at h'
    obtain ⟨rfl, ht⟩ := h'
    have := eq_of_map_nodup hn hm' hmem rfl
    simp only [Prod.mk.injEq] at this
    rw [← this.2.2, ht] at hb
    cases hb
  · rw [List.any_eq_true]
    exact ⟨(fv, vid, ty), hmem, by simp [hb]⟩

theorem any_unit_fresh {c : IngestCtx} {x : VarId} (hb : ∀ e ∈ c.vars, e.2.1 < x) :
    (c.vars.any fun (_, id, ty) => id == x && ty == .unit) = false := by
  rw [List.any_eq_false]
  rintro ⟨a, b, t⟩ hm' h'
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨rfl, -⟩ := h'
  exact Nat.lt_irrefl _ (hb _ hm')

theorem lookupVar_of_vars {c1 c2 : IngestCtx} (hv : c1.vars = c2.vars) (fv : FVarId) :
    c1.lookupVar? fv = c2.lookupVar? fv := by
  simp only [IngestCtx.lookupVar?, hv]

/-- `stripWorldArgs` after `resolveArgs` drops exactly the world-token arguments. -/
theorem strip_resolve (c0 : IngestCtx) (hn : (c0.vars.map (·.2.1)).Nodup) :
    ∀ (args : List (Lean.Compiler.LCNF.Arg .impure)) (ctx : IngestCtx) {ids ctx1 w},
      resolveArgs ctx args = .ok (ids, ctx1, w) → ctx.vars = c0.vars → (∀ e ∈ c0.vars, e.2.1 < ctx.nextVar) →
      stripWorldArgs c0 ids = dropFlags (args.map (argWorld c0)) ids
  | [], ctx, ids, ctx1, w, h, _, _ => by
    simp only [resolveArgs, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | a :: rest, ctx, ids, ctx1, w, h, hv, hb => by
    cases a with
    | fvar fv =>
      simp only [resolveArgs] at h
      split at h
      · rename_i vid ty hlk
        obtain ⟨⟨r1, c1, w1⟩, hr, h⟩ := bind_ok.1 h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        have hl0 : c0.lookupVar? fv = some (vid, ty) := by rw [lookupVar_of_vars hv.symm]; exact hlk
        rw [strip_cons, any_unit_lookup hl0 hn, strip_resolve c0 hn rest ctx hr hv hb]
        simp only [List.map_cons, argWorld, hl0, dropFlags]
      · simp at h
    | erased =>
      simp only [resolveArgs] at h
      obtain ⟨⟨r1, c1, w1⟩, hr, h⟩ := bind_ok.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1, strip_cons, any_unit_fresh (x := ctx.allocTemp.1) hb,
        strip_resolve c0 hn rest ctx.allocTemp.2 hr hv (fun e he => Nat.lt_succ_of_lt (hb e he))]
      simp only [List.map_cons, argWorld, dropFlags]
    | type e hp => cases hp

/-- `decl_entry_world`, also naming the entry context as `bindParams`' result. -/
theorem decl_entry_world' {d : Lean.Compiler.LCNF.Decl .impure} {pkgPfx : String}
    {callees : List (Lean.Name × CalleeInfo)} {dN : LNIR0.Decl}
    (hlow : lowerImpureDecl d pkgPfx 16384 callees = .ok dN)
    {code : Lean.Compiler.LCNF.Code .impure} (hcode : d.value = .code code)
    (hW : WorldParamsVoid d.params.toList)
    {args : List Val} {ρ : LEnv} (hbind : bindL? d.params.toList args [] = some ρ) :
    ∃ ctx1 body ctxE envN, CtxWF ctx1 ∧ VarAgree ctx1 ρ envN ∧
      (∃ lps w, bindParams { pkgPfx := pkgPfx, callees := callees } d.params.toList = .ok (lps, ctx1, w)) ∧
      lowerImpureCode 16384 ctx1 code = .ok (body, ctxE) ∧
      ∃ envP, bindParamList dN.params (eraseWorld d.params.toList args) [] = some envP ∧
        ∀ (progN : ProgEnv) (h : Heap) (Q : Val → Heap → Prop),
          OmniEval progN envN [] h body Q → OmniEval progN envP [] h dN.body Q := by
  obtain ⟨code', params, ctx1, wrapBody, retTy, body, ctxE, -, hv, hb, -, hc, rfl⟩ := lowerImpureDecl_inv hlow
  rw [hcode] at hv
  cases hv
  have hb0 := hb
  rw [bindParams_eq] at hb
  obtain ⟨newPs, env', us, h1, h2, h3, h4, h5⟩ :=
    bpFold_agree_world _ [] _ id _ args [] ρ [] [] hW hb hbind (empty_wf _ _) (by simp)
      (VarAgree.nil _ _)
  simp only [List.nil_append] at h1 h4
  subst h1
  refine ⟨_, body, ctxE, bindUnits us env', h5, h4, ⟨_, _, hb0⟩, hc, env', h3, ?_⟩
  intro progN h Q hev
  have := omni_prefixUnits us env' [] h body Q hev
  rw [show wrapBody body = prefixUnits us body from h2 body]
  exact this

/-- Every declaration with parameters lowers when `ingestDecls` succeeds. -/
theorem ingestDecls_lower {pkgPfx : String} {callees : List (Lean.Name × CalleeInfo)}
    {ds : List (Lean.Compiler.LCNF.Decl .impure)} {mds : List LNIR0.Decl}
    (hm : ingestDecls pkgPfx callees ds = .ok mds) {d} (hd : d ∈ ds) (hp : d.params.isEmpty = false) :
    ∃ dN, lowerImpureDecl d pkgPfx 16384 callees = .ok dN := by
  have key : ∀ (l : List (Lean.Compiler.LCNF.Decl .impure)) (l' : List LNIR0.Decl),
      Rel2 (fun a b => lowerImpureDecl a pkgPfx 16384 callees = .ok b) l l' → d ∈ l →
      ∃ dN, lowerImpureDecl d pkgPfx 16384 callees = .ok dN := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons a as ih =>
      intro l' hr hd'
      cases l' with
      | nil => exact hr.elim
      | cons b bs =>
        rcases List.mem_cons.1 hd' with rfl | h'
        · exact ⟨b, hr.1⟩
        · exact ih bs hr.2 h'
  exact key _ _ (mapM_ok_rel2 _ _ _ hm) (List.mem_filter.2 ⟨hd, by simp [hp]⟩)

end LeanNative.Proofs.Ingest
