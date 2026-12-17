import LeanNative.Proofs.Ingest.IngestUnfoldCases

/-!
# Track C (stream C4): typed invariants of the main ingest simulation

The main simulation (`IngestSoundness.sim_main`) fuses C1's conformity invariant (`EnvConf`, `HeapConf`,
`typedAux`) into the ingest simulation. This file holds its context-side pieces:

* `CtxTyped ctx Γ`: every variable of the class environment `Γ` is in ingest's variable table at a type of the
  same class (`lnirCls t = c`). With `EnvConf ρ Γ` it gives the value-conformity facts the `cases`/`box`
  steps need (`valClsB v (lnirCls ty)` at ingest's own type `ty`).
* `CalOK pkgPfx callees ctx`: the static fields ingest reads at call sites.
* `ERelT`/`JPT`: the join-point relation `JPOK` extended by the typing data of each join point
  (definition-site `Γc`, parameter classes, `typedAux`/`callsAux` of the body, `EnvConf` of the captured
  environment). Indexed by `J` (the typing table), so `typedAux`'s `jmp` check finds the entry.
* `simFrag`: a checked (`Bool`) code predicate (interim, see the module doc of `IngestSoundness`).
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

/-! ## Checked interim fragment -/

/-- Checked (`Bool`): every `let`/join-point binder is not a world token (`notVoidTy`), no `reset`/`reuse`,
    no `del`, every `cases` has at most one `default` (`CexDefault`), every `ctor` has layout-compatible
    `c.ssize ≤ 1` and every `sproj` reads a single-byte scalar (`scalarOfType? d.type == some .i8`,
    matching `LNIR0.Heap`'s single-slot `padTys` layout vs `LCNFEval`'s byte-granular scalar area), and
    every non-intrinsic call target is covered (`calleeCoveredB`) and, when untabled, not a runtime-shim
    name (`matchRuntimeShimFap?` maps such a call to the shim whatever the module declares; stream C2's
    `shimName_local_covered`). -/
def simFrag (decls : List (Lean.Compiler.LCNF.Decl .impure)) (callees : List (Lean.Name × CalleeInfo)) :
    Nat → Lean.Compiler.LCNF.Code .impure → Bool
  | 0, _ => false
  | fuel + 1, code =>
    match code with
    | .let d k =>
      notVoidTy d.type &&
        (match d.value with
         | .reset .. | .reuse .. => false
         | .ctor c _ _ => isBoolCtor c || decide (c.ssize ≤ 1)
         | .sproj .. => scalarOfType? d.type == some .i8
         | .fap fn _ _ =>
           (matchScalarPrimOp? fn).isSome ||
             (calleeCoveredB decls callees fn &&
               ((tabled callees fn).isSome ||
                 ((matchRuntimeShimFap? fn 1).isNone && (matchRuntimeShimFap? fn 2).isNone)))
         | _ => true) &&
        simFrag decls callees fuel k
    | .jp (.mk _ _ ps _ b) k =>
      ps.toList.all (fun p => notVoidTy p.type) && simFrag decls callees fuel b && simFrag decls callees fuel k
    | .cases (.mk _ _ _ alts) =>
      decide (defCount alts.toList ≤ 1) && alts.toList.all fun alt => simFrag decls callees fuel alt.getCode
    | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k | .inc _ _ _ _ k
    | .dec _ _ _ _ _ k => simFrag decls callees fuel k
    | .jmp _ _ | .return _ | .unreach _ => true
    | .del .. | .fun .. => false

theorem shim_none_of_12 {fn : Lean.Name} (h1 : matchRuntimeShimFap? fn 1 = none)
    (h2 : matchRuntimeShimFap? fn 2 = none) : ∀ m, matchRuntimeShimFap? fn m = none := by
  intro m
  by_cases e1 : m = 1
  · subst e1; exact h1
  by_cases e2 : m = 2
  · subst e2; exact h2
  have b1 : (m == 1) = false := by simpa using e1
  have b2 : (m == 2) = false := by simpa using e2
  simp [matchRuntimeShimFap?, b1, b2]

/-- Checked program-level interim predicate: every declaration's parameters are not world tokens and its body
    is in `simFrag`. -/
def progSimFrag (prog : LProg) (callees : List (Lean.Name × CalleeInfo)) : Bool :=
  prog.decls.all fun d =>
    d.params.toList.all (fun p => notVoidTy p.type) &&
      match d.value with
      | .code c => simFrag prog.decls callees 16384 c
      | .extern _ => true

theorem progSimFrag_decl {prog : LProg} {callees} (h : progSimFrag prog callees = true)
    {d : Lean.Compiler.LCNF.Decl .impure} (hd : d ∈ prog.decls) {c : Lean.Compiler.LCNF.Code .impure}
    (hv : d.value = .code c) :
    (∀ p ∈ d.params.toList, notVoidTy p.type = true) ∧ simFrag prog.decls callees 16384 c = true := by
  simp only [progSimFrag, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h d hd
  rw [hv] at h2
  exact ⟨h1, h2⟩

/-! ## Class link between `Γ` and ingest's variable table -/

def CtxTyped (ctx : IngestCtx) (Γ : TEnv) : Prop :=
  ∀ x c, Γ.cls x = some c → ∃ vid t, ctx.lookupVar? x = some (vid, t) ∧ lnirCls t = c

def CalOK (pkgPfx : String) (callees : List (Lean.Name × CalleeInfo)) (ctx : IngestCtx) : Prop :=
  ctx.callees = callees ∧ ctx.pkgPfx = pkgPfx

theorem lookupVar_of_vars' {c1 c2 : IngestCtx} (hv : c2.vars = c1.vars) (fv : FVarId) :
    c2.lookupVar? fv = c1.lookupVar? fv := by
  unfold IngestCtx.lookupVar?; rw [hv]

/-- Only the variable table matters (stated unfolded: `CtxTyped c2 Γ`). -/
theorem CtxTyped.of_vars {c1 c2 : IngestCtx} {Γ : TEnv} (hv : c2.vars = c1.vars) (h : CtxTyped c1 Γ) :
    ∀ x cl, Γ.cls x = some cl → ∃ vid t, c2.lookupVar? x = some (vid, t) ∧ lnirCls t = cl := by
  intro x cl hx
  obtain ⟨vid, t, hl, ht⟩ := h x cl hx
  exact ⟨vid, t, by rw [lookupVar_of_vars' hv]; exact hl, ht⟩

theorem CtxTyped.alloc {ctx : IngestCtx} {Γ : TEnv} (h : CtxTyped ctx Γ) (x : FVarId) {ty : LNIRType} {c : TCls}
    (hc : lnirCls ty = c) : CtxTyped (ctx.allocVar x ty).2 ((x, c) :: Γ) := by
  intro y c' hy
  by_cases hxy : (x == y) = true
  · have e : x = y := fvarId_beq_iff.1 hxy
    subst e
    simp only [TEnv.cls, List.find?_cons, hxy, Option.map_some, Option.some.injEq] at hy
    subst hy
    exact ⟨_, _, lookupVar_allocVar_self ctx x ty, hc⟩
  · have hne : (x == y) = false := by simpa using hxy
    have hy' : Γ.cls y = some c' := by
      simpa [TEnv.cls, List.find?_cons, hne] using hy
    obtain ⟨vid, t, hl, ht⟩ := h y c' hy'
    refine ⟨vid, t, ?_, ht⟩
    rw [lookupVar_allocVar_ne ctx ty (fun e => by subst e; simp [fvarId_beq_self] at hne)]
    exact hl

theorem CtxTyped.cls {ctx : IngestCtx} {Γ : TEnv} (h : CtxTyped ctx Γ) {x : FVarId} {cl : TCls}
    (hx : Γ.cls x = some cl) {vid : VarId} {t : LNIRType} (hl : ctx.lookupVar? x = some (vid, t)) :
    lnirCls t = cl := by
  obtain ⟨vid', t', hl', ht'⟩ := h x cl hx
  rw [hl] at hl'; cases hl'; exact ht'

/-- Value conformity at ingest's own type. -/
theorem valCls_at {ctx : IngestCtx} {Γ : TEnv} {ρ : LEnv} (hT : CtxTyped ctx Γ) (hE : EnvConf ρ Γ)
    {x : FVarId} {c : TCls} (hx : Γ.cls x = some c) {v : Val} (hv : ρ.lookup? x = some v)
    {vid : VarId} {t : LNIRType} (hl : ctx.lookupVar? x = some (vid, t)) : valClsB v (lnirCls t) = true := by
  rw [hT.cls hx hl]
  obtain ⟨w, hw, hc⟩ := hE x c hx
  rw [hv] at hw; cases hw; exact hc

theorem classify_tcls {ty : Lean.Expr} {c : TCls} {t : LNIRType} (h : tclsOf? ty = some c)
    (ht : classifyImpureType? ty = .ok t) : lnirCls t = c := by
  obtain ⟨t', h1, h2⟩ := classify_of_tclsOf h
  rw [ht] at h1; cases h1; exact h2

/-! ## Parameter binding keeps the link -/

theorem bpFold_typed {pfx : String} {cal : List (Lean.Name × CalleeInfo)} : ∀ (ps : List (Lean.Compiler.LCNF.Param .impure)) (st r)
    (cs : List TCls) (Γ : TEnv), ps.foldlM bpStep st = .ok r → paramCls? ps = some cs →
    CtxTyped st.2.1 Γ → CtxTyped r.2.1 (bindCls ps cs Γ) ∧
      (CalOK pfx cal st.2.1 → CalOK pfx cal r.2.1)
  | [], st, r, cs, Γ, h, hc, hT => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [paramCls?, List.mapM_nil, pure, Option.some.injEq] at hc
    subst hc
    exact ⟨hT, id⟩
  | p :: ps, ⟨acc, c, wrap⟩, r, cs, Γ, h, hc, hT => by
    obtain ⟨c0, cs', hc0, hcs, rfl⟩ := paramCls_cons hc
    simp only [List.foldlM] at h
    obtain ⟨st', hs, h⟩ := bind_ok.1 h
    simp only [bpStep] at hs
    obtain ⟨ty, hty, hs⟩ := bind_ok.1 hs
    have hcl := classify_tcls hc0 hty
    have hst : st'.2.1 = (c.allocVar p.fvarId ty).2 := by
      split at hs <;> (simp only [Except.ok.injEq] at hs; rw [← hs])
    obtain ⟨h1, h2⟩ := bpFold_typed ps st' r cs' ((p.fvarId, c0) :: Γ) h hcs
      (by rw [hst]; exact hT.alloc p.fvarId hcl)
    refine ⟨?_, fun hC => h2 (by rw [hst]; exact hC)⟩
    simpa [bindCls, List.zip_cons_cons, List.foldl_cons] using h1

/-! ## Typed join-point relation -/

section JP

variable (decls : List (Lean.Compiler.LCNF.Decl .impure)) (callees : List (Lean.Name × CalleeInfo))
  (pkgPfx : String) (r : TCls)

/-- One LCNF join-point entry, its `LNIR0` entry, and the typing data of its definition site. -/
def ERelT (R : IngestCtx → List (FVarId × List TCls) → List LJPEntry → JPEnv → Prop) (e : LJPEntry)
    (eN : JPEntry) (jid : JoinPointId) (cs : List TCls) : Prop :=
  match e, eN with
  | .mk fid ps capEnv capJps body, .mk jid' lps capEnvN capJpsN bodyN =>
    jid' = jid ∧ ∃ (ctxD ctxBody : IngestCtx) (wrapB : LNIR0.Code → LNIR0.Code) (lnB : LNIR0.Code)
      (ctx2 : IngestCtx) (n' : Nat) (Γc : TEnv) (Jc : List (FVarId × List TCls)) (nT mC fS : Nat),
      CtxWF ctxD ∧ NoUnit ctxD ∧ jid = ctxD.nextJp ∧
      (∀ p ∈ ps, classifyImpureType? p.type ≠ .ok .unit) ∧
      bindParams (ctxD.allocJp fid).2 ps = .ok (lps, ctxBody, wrapB) ∧
      lowerImpureCode n' ctxBody body = .ok (lnB, ctx2) ∧ bodyN = wrapB lnB ∧
      VarAgree ctxD capEnv capEnvN ∧ paramCls? ps = some cs ∧ EnvConf capEnv Γc ∧ CtxTyped ctxD Γc ∧
      CalOK pkgPfx callees ctxD ∧
      typedAux nT (bindCls ps cs Γc) ((fid, cs) :: Jc) r body = true ∧
      callsAux decls callees mC (bindCls ps cs Γc) body = true ∧ simFrag decls callees fS body = true ∧
      R ctxD Jc capJps capJpsN

/-- Typed join-point tables related up to capture depth `k`: every join point the typing table `J` knows is
    resolved by ingest, held by both runtime tables, and related by `ERelT`. -/
def JPT : Nat → IngestCtx → List (FVarId × List TCls) → List LJPEntry → JPEnv → Prop
  | 0, _, J, _, _ => ∀ fv cs, (J.find? (·.1 == fv)).map (·.2) = some cs → False
  | k + 1, ctx, J, jps, jpsN => ∀ fv cs, (J.find? (·.1 == fv)).map (·.2) = some cs →
      ∃ jid e eN, ctx.lookupJp? fv = some jid ∧ jps.find? (fun e => e.id == fv) = some e ∧
        jpsN.find? (fun e => e.id == jid) = some eN ∧ ERelT decls callees pkgPfx r (JPT k) e eN jid cs

theorem ERelT_mono {R R' : IngestCtx → List (FVarId × List TCls) → List LJPEntry → JPEnv → Prop}
    (hm : ∀ c J a b, R c J a b → R' c J a b) {e eN jid cs}
    (h : ERelT decls callees pkgPfx r R e eN jid cs) : ERelT decls callees pkgPfx r R' e eN jid cs := by
  cases e; cases eN
  obtain ⟨h1, ctxD, ctxBody, wrapB, lnB, ctx2, n', Γc, Jc, nT, mC, fS, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    a10, a11, a12, a13, a14, a15, a16⟩ := h
  exact ⟨h1, ctxD, ctxBody, wrapB, lnB, ctx2, n', Γc, Jc, nT, mC, fS, a1, a2, a3, a4, a5, a6, a7, a8, a9,
    a10, a11, a12, a13, a14, a15, hm _ _ _ _ a16⟩

theorem JPT_mono : ∀ (k : Nat) (ctx : IngestCtx) (J) (jps : List LJPEntry) (jpsN : JPEnv),
    JPT decls callees pkgPfx r k ctx J jps jpsN → JPT decls callees pkgPfx r (k + 1) ctx J jps jpsN
  | 0, _, _, _, _, h => fun fv cs hf => (h fv cs hf).elim
  | k + 1, _, _, _, _, h => fun fv cs hf => by
    obtain ⟨jid, e, eN, h1, h2, h3, h4⟩ := h fv cs hf
    exact ⟨jid, e, eN, h1, h2, h3, ERelT_mono decls callees pkgPfx r (JPT_mono k) h4⟩

theorem JPT_get {k : Nat} {ctx : IngestCtx} {J} {jps : List LJPEntry} {jpsN : JPEnv}
    (h : JPT decls callees pkgPfx r k ctx J jps jpsN) {fv cs}
    (hf : (J.find? (·.1 == fv)).map (·.2) = some cs) :
    ∃ jid e eN, ctx.lookupJp? fv = some jid ∧ jps.find? (fun e => e.id == fv) = some e ∧
      jpsN.find? (fun e => e.id == jid) = some eN ∧ ERelT decls callees pkgPfx r (JPT decls callees pkgPfx r k) e eN jid cs := by
  cases k with
  | zero => exact (h fv cs hf).elim
  | succ k =>
    obtain ⟨jid, e, eN, h1, h2, h3, h4⟩ := h fv cs hf
    exact ⟨jid, e, eN, h1, h2, h3, ERelT_mono decls callees pkgPfx r (JPT_mono decls callees pkgPfx r k) h4⟩

theorem JPT_ctx {k : Nat} {c1 c2 : IngestCtx} {J} {jps : List LJPEntry} {jpsN : JPEnv}
    (hj : c2.jps = c1.jps) (h : JPT decls callees pkgPfx r k c1 J jps jpsN) :
    JPT decls callees pkgPfx r k c2 J jps jpsN := by
  have hl : ∀ fv, c2.lookupJp? fv = c1.lookupJp? fv := fun fv => by
    unfold IngestCtx.lookupJp?; rw [hj]
  cases k with
  | zero => exact h
  | succ k =>
    intro fv cs hf
    obtain ⟨jid, e, eN, h1, h2, h3, h4⟩ := h fv cs hf
    exact ⟨jid, e, eN, by rw [hl]; exact h1, h2, h3, h4⟩

theorem JPT_nil (ctx : IngestCtx) (jps : List LJPEntry) (jpsN : JPEnv) :
    JPT decls callees pkgPfx r 0 ctx [] jps jpsN := fun _ _ hf => by simp at hf

/-- Defining a join point extends all three tables in step. -/
theorem JPT_jp {k : Nat} {ctx : IngestCtx} (hw : CtxWF ctx) {J} {jps : List LJPEntry} {jpsN : JPEnv}
    (hJ : JPT decls callees pkgPfx r k ctx J jps jpsN) {fid ps ρ body lps env bodyN cs}
    (hE : ERelT decls callees pkgPfx r (JPT decls callees pkgPfx r k) (.mk fid ps ρ jps body)
      (.mk ctx.nextJp lps env jpsN bodyN) ctx.nextJp cs) :
    JPT decls callees pkgPfx r (k + 1) (ctx.allocJp fid).2 ((fid, cs) :: J)
      (.mk fid ps ρ jps body :: jps.filter (fun e => e.id != fid))
      (.mk ctx.nextJp lps env jpsN bodyN :: jpsN.filter (fun e => e.id != ctx.nextJp)) := by
  intro fv cs' hf
  by_cases he : (fid == fv) = true
  · have e1 : fid = fv := fvarId_beq_iff.1 he
    subst e1
    simp only [List.find?_cons, he, Option.map_some, Option.some.injEq] at hf
    subst hf
    refine ⟨ctx.nextJp, _, _, ?_, List.find?_cons_of_pos (by rw [ljp_id_beq]; exact he),
      List.find?_cons_of_pos (by simp [JPEntry.id]), hE⟩
    rw [lookupJp_allocJp]; simp [he]
  · have hne : (fid == fv) = false := by simpa using he
    simp only [List.find?_cons, hne] at hf
    obtain ⟨jid, e, eN, h1, h2, h3, h4⟩ := JPT_get decls callees pkgPfx r hJ hf
    have hlt := lookupJp_lt hw h1
    refine ⟨jid, e, eN, ?_, ?_, ?_, h4⟩
    · rw [lookupJp_allocJp]; simp [hne, h1]
    · rw [List.find?_cons_of_neg (by rw [ljp_id_beq]; simp [hne]), find_jp_filter hne]; exact h2
    · rw [List.find?_cons_of_neg (by
        show ¬ (ctx.nextJp == jid) = true
        intro he; rw [beq_iff_eq.1 he] at hlt; exact Nat.lt_irrefl _ hlt)]
      rw [find?_filter_of _ _ (fun x hx => by
        have hx' : x.id = jid := beq_iff_eq.1 hx
        show (x.id != ctx.nextJp) = true
        rw [bne_iff_ne, hx']; exact Nat.ne_of_lt hlt)]
      exact h3

end JP

end LeanNative.Proofs.Ingest
