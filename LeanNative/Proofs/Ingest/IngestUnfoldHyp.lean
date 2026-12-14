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

/-- A tabled callee that is also a local declaration `d` (real ingest tables local callees, with
    `sym = mangleDeclName pkgPfx fn`): its table entry must be the one `calleeInfo?` computes from `d`'s own
    signature (not `@[extern]`, `keep` = non-`lcVoid` parameters, `arity` = parameter count). The symbol
    side (`calleeCallSym = mangleDeclName pkgPfx fn`) is checked by `MangleInjective`. Then ingest's tabled
    call is the internal call of `d`'s lowering (`tabledLocal_callSym`, `ingestDecls_find`). -/
def localTabledOK (d : Lean.Compiler.LCNF.Decl .impure) (info : CalleeInfo) : Bool :=
  !info.isExtern && info.keep == d.params.toList.map (fun p => !p.type.isVoid) &&
  info.arity == d.params.size

/-- One call target is covered. -/
def calleeCoveredB (decls : List (Lean.Compiler.LCNF.Decl .impure))
    (callees : List (Lean.Name × CalleeInfo)) (fn : Lean.Name) : Bool :=
  (matchScalarPrimOp? fn).isSome ||
  (match findLocalIn decls fn, tabled callees fn with
   | some _, none => true
   | some d, some info => localTabledOK d info
   | none, some _ => true
   | none, none => false)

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

/-- Checked symbol discipline of the module (`Bool`): distinct mangled names; a tabled non-extern callee
    that is a declaration name calls exactly its own mangled name (real ingest: `sym = mangleDeclName pkgPfx fn`
    for local callees), every other tabled call symbol is no declaration name; the constant-read wrapper of a
    nullary non-extern callee is no declaration name; no declaration name is in the shim namespace. -/
def MangleInjective (pkgPfx : String) (names : List Lean.Name)
    (callees : List (Lean.Name × CalleeInfo)) : Bool :=
  let ns := names.map (mangleDeclName pkgPfx)
  decide ns.Nodup &&
  callees.all (fun e =>
    (if names.contains e.1 && !e.2.isExtern then calleeCallSym e.2 == mangleDeclName pkgPfx e.1
     else !ns.contains (calleeCallSym e.2)) &&
    (!(e.2.arity == 0 && !e.2.isExtern) || !ns.contains (constReadSym e.2.sym))) &&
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

theorem mangleInjective_entry (hs : MangleInjective pkgPfx (ds.map (·.name)) callees = true)
    {e} (he : e ∈ callees) :
    (if (ds.map (·.name)).contains e.1 && !e.2.isExtern then
        calleeCallSym e.2 == mangleDeclName pkgPfx e.1
      else !((ds.map (·.name)).map (mangleDeclName pkgPfx)).contains (calleeCallSym e.2)) = true ∧
    (!(e.2.arity == 0 && !e.2.isExtern) ||
      !((ds.map (·.name)).map (mangleDeclName pkgPfx)).contains (constReadSym e.2.sym)) = true := by
  unfold MangleInjective at hs
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hs
  exact Bool.and_eq_true _ _ ▸ hs.1.2 e he

/-- A tabled call symbol that is not a local non-extern callee's misses the module. -/
theorem mangleInjective_callSym (hs : MangleInjective pkgPfx (ds.map (·.name)) callees = true)
    {e} (he : e ∈ callees) (hnl : e.1 ∉ ds.map (·.name) ∨ e.2.isExtern = true) :
    calleeCallSym e.2 ∉ (ds.map (·.name)).map (mangleDeclName pkgPfx) := by
  have h := (mangleInjective_entry hs he).1
  have hc : ((ds.map (·.name)).contains e.1 && !e.2.isExtern) = false := by
    rcases hnl with h1 | h1
    · simp [List.contains_eq_mem, h1]
    · simp [h1]
  rw [hc] at h
  simpa [List.contains_eq_mem] using h

/-- A tabled local non-extern callee calls its own mangled name. -/
theorem mangleInjective_callSym_local (hs : MangleInjective pkgPfx (ds.map (·.name)) callees = true)
    {e} (he : e ∈ callees) (hl : e.1 ∈ ds.map (·.name)) (hx : e.2.isExtern = false) :
    calleeCallSym e.2 = mangleDeclName pkgPfx e.1 := by
  have h := (mangleInjective_entry hs he).1
  have hc : ((ds.map (·.name)).contains e.1 && !e.2.isExtern) = true := by
    simp [List.contains_eq_mem, hl, hx]
  rw [hc] at h
  simpa using h

theorem mangleInjective_constRead (hs : MangleInjective pkgPfx (ds.map (·.name)) callees = true)
    {e} (he : e ∈ callees) (h0 : e.2.arity = 0) (hx : e.2.isExtern = false) :
    constReadSym e.2.sym ∉ (ds.map (·.name)).map (mangleDeclName pkgPfx) := by
  have h := (mangleInjective_entry hs he).2
  simp only [h0, hx, beq_self_eq_true, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact h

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

/-- `find?` hit: the entry's key matches. -/
theorem tabled_key {fn info} (h : tabled callees fn = some info) : ∃ e ∈ callees, e.1 = fn ∧ e.2 = info := by
  unfold tabled at h
  cases hf : callees.find? (·.1 == fn) with
  | none => simp [hf] at h
  | some e =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hk := List.find?_some hf
    exact ⟨e, List.mem_of_find?_eq_some hf, beq_iff_eq.1 hk, h⟩

theorem findLocalIn_mem {decls : List (Lean.Compiler.LCNF.Decl .impure)} {fn d}
    (h : findLocalIn decls fn = some d) : d ∈ decls ∧ d.name = fn ∧ d.params.isEmpty = false := by
  unfold findLocalIn at h
  have hk := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
  exact ⟨List.mem_of_find?_eq_some h, hk.1, hk.2⟩

/-- **Tabled local callee = internal call.** If `fn` is a local declaration `d` (with parameters) that is
    also tabled with a `localTabledOK` entry, ingest's tabled call symbol is `d`'s mangled name and finds
    exactly `d`'s lowering in the module, and the kept arguments are all of them when `d` has no `lcVoid`
    parameter (`keepArgs_all`). -/
theorem tabledLocal_callSym (hm : ingestDecls pkgPfx callees ds = .ok mds)
    (hs : MangleInjective pkgPfx (ds.map (·.name)) callees = true) {fn d info dN}
    (hd : findLocalIn ds fn = some d) (ht : tabled callees fn = some info)
    (hok : localTabledOK d info = true)
    (hl : lowerImpureDecl d pkgPfx 16384 callees = .ok dN) :
    calleeCallSym info = mangleDeclName pkgPfx fn ∧
    mds.find? (·.name == calleeCallSym info) = some dN := by
  obtain ⟨hdm, rfl, hp⟩ := findLocalIn_mem hd
  obtain ⟨e, he, he1, rfl⟩ := tabled_key ht
  have hx : e.2.isExtern = false := by
    simp only [localTabledOK, Bool.and_eq_true, Bool.not_eq_true'] at hok; exact hok.1.1
  have hsym := mangleInjective_callSym_local hs he (he1 ▸ List.mem_map_of_mem hdm) hx
  rw [he1] at hsym
  exact ⟨hsym, by rw [hsym]; exact ingestDecls_find hm hs hdm hp hl⟩

end ModuleFacts

/-- `keepArgs` with an all-`true` mask of the right length keeps every argument. -/
theorem keepArgs_all : ∀ (ks : List Bool) (ids : List VarId), (∀ b ∈ ks, b = true) → ids.length = ks.length →
    keepArgs ks ids = ids
  | [], [], _, _ => rfl
  | k :: ks, a :: as, h, hl => by
    rw [h k (List.mem_cons_self ..)]
    simp only [keepArgs]
    rw [keepArgs_all ks as (fun b hb => h b (List.mem_cons_of_mem _ hb)) (by simpa using hl)]
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

/-- A `localTabledOK` entry of a declaration without `lcVoid` parameters keeps every argument. -/
theorem localTabledOK_keep_all {d : Lean.Compiler.LCNF.Decl .impure} {info : CalleeInfo}
    (hok : localTabledOK d info = true) (hv : ∀ p ∈ d.params.toList, p.type.isVoid = false)
    (ids : List VarId) (hlen : ids.length = d.params.size) : keepArgs info.keep ids = ids := by
  simp only [localTabledOK, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
  apply keepArgs_all
  · intro b hb
    rw [hok.1.2] at hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    simp [hv p hp]
  · rw [hok.1.2, List.length_map, hlen, Array.length_toList]


end LeanNative.Proofs.Ingest
