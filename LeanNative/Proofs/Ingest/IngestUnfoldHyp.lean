import LeanNative.Semantics.LCNFEval
import LeanNative.Semantics.OmniEval
import LeanNative.Proofs.Ingest.IngestUnfold
import LeanNative.Proofs.Ingest.IngestRel

/-!
# Track C (stream C4): checked program-level hypotheses of `ingest_sound` (brief §3 amendment)

The statement of brief §3 is false as written (`IngestUnfoldCexCall`): `OracleAgree` leaves untabled
non-local callees free, and `hmod` does not pin down which declaration `OmniEval.callInternal` finds.
Following the mission rule, the fix is a *checked* fragment restriction, never a trust hypothesis:

* `CalleesCovered decls callees d` (Bool): every `fap`/`pap` target in `d`'s body is a scalar
  intrinsic (`matchScalarPrimOp?`), an *untabled* local declaration with parameters (LCNF `fapLocal`,
  ingest's mangled call), or a *tabled* non-local name (LCNF `fapExt`, ingest's `CalleeInfo` call,
  related by `OracleAgree` (a)/(c)). Runtime-shim names (`matchRuntimeShimFap?`) are deliberately not
  covered: `OracleAgree` says nothing about `lean_native_rt_nat_add` & co., so allowing them would
  re-open gap (a).
* `ingestDecls pkgPfx callees lp.decls = .ok m.decls`: `m` is ingest's own output, the pure core of
  `ingestLocalImpureModule` (declarations with parameters, in order).
* `MangleInjective pkgPfx names callees` (Bool): the mangled declaration names are pairwise distinct,
  no tabled callee's call symbol (`calleeCallSym`, `__lnir_const_*`) is a declaration name, and no
  declaration name starts with `lean_native_rt_` (the shim namespace).

`find?` lemmas: under these, `OmniEval.callInternal` on a local callee's mangled name finds exactly
its lowering, and every tabled / shim symbol misses `m.decls` (so `callExtern` applies).
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

/-- Callee lookup in the `CalleeInfo` table, as `IngestCtx.lookupCallee?`. -/
def tabled (callees : List (Lean.Name × CalleeInfo)) (fn : Lean.Name) : Option CalleeInfo :=
  (callees.find? (·.1 == fn)).map (·.2)

/-- `findLocal` on a declaration list. -/
def findLocalIn (decls : List (Lean.Compiler.LCNF.Decl .impure)) (fn : Lean.Name) :
    Option (Lean.Compiler.LCNF.Decl .impure) :=
  decls.find? (fun d => d.name == fn && !d.params.isEmpty)

/-- One call target is covered. -/
def calleeCoveredB (decls : List (Lean.Compiler.LCNF.Decl .impure))
    (callees : List (Lean.Name × CalleeInfo)) (fn : Lean.Name) : Bool :=
  (matchScalarPrimOp? fn).isSome ||
  ((findLocalIn decls fn).isSome && (tabled callees fn).isNone) ||
  ((findLocalIn decls fn).isNone && (tabled callees fn).isSome)

/-- Every call target of `d`'s body is covered (checked, `Bool`). -/
def CalleesCovered (decls : List (Lean.Compiler.LCNF.Decl .impure))
    (callees : List (Lean.Name × CalleeInfo)) (d : Lean.Compiler.LCNF.Decl .impure) : Bool :=
  match d.value with
  | .code c => (collectCalleeNames 16384 c).all (calleeCoveredB decls callees)
  | .extern _ => true

/-- Pure core of `ingestLocalImpureModule`: lower every declaration with parameters, in order. -/
def ingestDecls (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo))
    (ds : List (Lean.Compiler.LCNF.Decl .impure)) : Except String (List LNIR0.Decl) :=
  (ds.filter (fun d => !d.params.isEmpty)).mapM (fun d => lowerImpureDecl d pkgPfx 16384 callees)

/-- Checked symbol discipline of the module (`Bool`). -/
def MangleInjective (pkgPfx : String) (names : List Lean.Name)
    (callees : List (Lean.Name × CalleeInfo)) : Bool :=
  let ns := names.map (mangleDeclName pkgPfx)
  decide ns.Nodup &&
  callees.all (fun e => !ns.contains (calleeCallSym e.2) && !ns.contains (constReadSym e.2.sym)) &&
  ns.all (fun s => !s.startsWith "lean_native_rt_")

/-- The source code of a declaration (`.code c`; an `extern` value has no code and is outside the
    fragment, so `unreach` is a placeholder never reached under `DeclInFragment`). -/
def codeOf (d : Lean.Compiler.LCNF.Decl .impure) : Lean.Compiler.LCNF.Code .impure :=
  match d.value with
  | .code c => c
  | .extern _ => .unreach (.const `lcErased [])

theorem codeOf_eq {d : Lean.Compiler.LCNF.Decl .impure} {c} (h : d.value = .code c) : codeOf d = c := by
  simp [codeOf, h]

/-! ## Witnesses -/

theorem mangleInjective_main : MangleInjective "" [`main] [] = true := by decide
theorem mangleInjective_dup_refuted : MangleInjective "" [`main, `main] [] = false := by decide

/-! ## `find?` lemmas -/

/-- Pointwise relation of two lists (no `inductive`: `Proofs/**` path rule). -/
def Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Rel2 R as bs
  | _, _ => False

theorem mapM_ok_rel2 {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (l' : List β), l.mapM f = .ok l' → Rel2 (fun a b => f a = .ok b) l l'
  | [], l', h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; trivial
  | a :: as, l', h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i bs hbs
        simp only [Except.ok.injEq] at h; subst h
        exact ⟨hb, mapM_ok_rel2 f as bs hbs⟩

theorem rel2_lower_names {pkgPfx callees} : ∀ (l : List (Lean.Compiler.LCNF.Decl .impure)) (l' : List LNIR0.Decl),
    Rel2 (fun a b => lowerImpureDecl a pkgPfx 16384 callees = .ok b) l l' →
    l'.map (·.name) = l.map (fun d => mangleDeclName pkgPfx d.name)
  | [], [], _ => rfl
  | a :: as, b :: bs, ⟨hab, hr⟩ => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := lowerImpureDecl_inv hab
    simp only [List.map_cons, rel2_lower_names as bs hr]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem rel2_lower_mem {pkgPfx callees} {d dN} (hl : lowerImpureDecl d pkgPfx 16384 callees = .ok dN) :
    ∀ (l : List (Lean.Compiler.LCNF.Decl .impure)) (l' : List LNIR0.Decl),
    Rel2 (fun a b => lowerImpureDecl a pkgPfx 16384 callees = .ok b) l l' → d ∈ l → dN ∈ l'
  | [], [], _, hd => by cases hd
  | a :: as, b :: bs, ⟨hab, hr⟩, hd => by
    rcases List.mem_cons.1 hd with rfl | h'
    · rw [hl] at hab; cases hab; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (rel2_lower_mem hl as bs hr h')
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

theorem find_of_nodup_name : ∀ {l : List LNIR0.Decl} {x : LNIR0.Decl},
    (l.map (·.name)).Nodup → x ∈ l → l.find? (·.name == x.name) = some x
  | [], _, _, hx => by cases hx
  | y :: ys, x, hn, hx => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    by_cases hyx : y.name = x.name
    · simp only [hyx, beq_self_eq_true]
      rcases List.mem_cons.1 hx with rfl | hx'
      · rfl
      · exact absurd (hyx ▸ List.mem_map_of_mem hx') hn.1
    · have hb : (y.name == x.name) = false := by simpa using hyx
      simp only [hb]
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact absurd rfl hyx
      · exact find_of_nodup_name hn.2 hx'

section ModuleFacts

variable {pkgPfx : String} {callees : List (Lean.Name × CalleeInfo)}
  {ds : List (Lean.Compiler.LCNF.Decl .impure)} {mds : List LNIR0.Decl}

theorem ingestDecls_names (hm : ingestDecls pkgPfx callees ds = .ok mds) :
    mds.map (·.name) = (ds.filter (fun d => !d.params.isEmpty)).map (fun d => mangleDeclName pkgPfx d.name) := by
  exact rel2_lower_names _ _ (mapM_ok_rel2 _ _ _ hm)

theorem ingestDecls_mem (hm : ingestDecls pkgPfx callees ds = .ok mds) {d dN}
    (hd : d ∈ ds) (hp : d.params.isEmpty = false) (hl : lowerImpureDecl d pkgPfx 16384 callees = .ok dN) :
    dN ∈ mds := by
  exact rel2_lower_mem hl _ _ (mapM_ok_rel2 _ _ _ hm) (List.mem_filter.2 ⟨hd, by simp [hp]⟩)

theorem ingestDecls_nodup (hm : ingestDecls pkgPfx callees ds = .ok mds)
    (hs : MangleInjective pkgPfx (ds.map (·.name)) callees = true) : (mds.map (·.name)).Nodup := by
  rw [ingestDecls_names hm]
  simp only [MangleInjective, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hsub : ((ds.filter (fun d => !d.params.isEmpty)).map (fun d => mangleDeclName pkgPfx d.name)).Sublist
      ((ds.map (·.name)).map (mangleDeclName pkgPfx)) := by
    rw [List.map_map]; exact (List.filter_sublist).map _
  exact hsub.nodup hs.1.1

/-- A local callee's mangled name finds exactly its lowering. -/
theorem ingestDecls_find (hm : ingestDecls pkgPfx callees ds = .ok mds)
    (hs : MangleInjective pkgPfx (ds.map (·.name)) callees = true) {d dN}
    (hd : d ∈ ds) (hp : d.params.isEmpty = false) (hl : lowerImpureDecl d pkgPfx 16384 callees = .ok dN) :
    mds.find? (·.name == mangleDeclName pkgPfx d.name) = some dN := by
  have hname : dN.name = mangleDeclName pkgPfx d.name := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := lowerImpureDecl_inv hl; rfl
  rw [← hname]
  exact find_of_nodup_name (ingestDecls_nodup hm hs) (ingestDecls_mem hm hd hp hl)

/-- A symbol that is no mangled declaration name misses `m.decls`. -/
theorem ingestDecls_find_none (hm : ingestDecls pkgPfx callees ds = .ok mds) {sym : String}
    (hsym : sym ∉ (ds.map (·.name)).map (mangleDeclName pkgPfx)) :
    mds.find? (·.name == sym) = none := by
  rw [List.find?_eq_none]
  intro x hx hb
  have hxn : x.name ∈ mds.map (·.name) := List.mem_map_of_mem hx
  rw [ingestDecls_names hm, beq_iff_eq.1 hb] at hxn
  rw [List.map_map] at hsym
  exact hsym (((List.filter_sublist).map _).subset hxn)

theorem mangleInjective_callSym (hs : MangleInjective pkgPfx (ds.map (·.name)) callees = true)
    {e} (he : e ∈ callees) :
    calleeCallSym e.2 ∉ (ds.map (·.name)).map (mangleDeclName pkgPfx) ∧
    constReadSym e.2.sym ∉ (ds.map (·.name)).map (mangleDeclName pkgPfx) := by
  simp only [MangleInjective, Bool.and_eq_true, List.all_eq_true] at hs
  have := hs.1.2 e he
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
  exact this

theorem mangleInjective_shim (hs : MangleInjective pkgPfx (ds.map (·.name)) callees = true)
    {sym : String} (hp : sym.startsWith "lean_native_rt_" = true) :
    sym ∉ (ds.map (·.name)).map (mangleDeclName pkgPfx) := by
  simp only [MangleInjective, Bool.and_eq_true, List.all_eq_true] at hs
  intro hm
  have := hs.2 sym hm
  rw [hp] at this; exact absurd this (by decide)

/-- `callees.find?` hit is a member (for `mangleInjective_callSym`). -/
theorem tabled_mem {fn info} (h : tabled callees fn = some info) : ∃ e ∈ callees, e.2 = info := by
  unfold tabled at h
  cases hf : callees.find? (·.1 == fn) with
  | none => simp [hf] at h
  | some e =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    exact ⟨e, List.mem_of_find?_eq_some hf, h⟩

end ModuleFacts

end LeanNative.Proofs.Ingest
