import LeanNative.Proofs.Ingest.IngestUnfoldHeapP
import LeanNative.Proofs.Ingest.LCNFConform

/-!
# Track C (stream C4): `cases` and `box` simulation steps from value conformity

`cases` is lowered by the scrutinee's *ingest* type (`scalar s` ↦ word-literal alternatives, otherwise
constructor alternatives), and `box` by its source's ingest type. Both steps are true once the scrutinee /
source value conforms to that type (`valClsB v (lnirCls ty)`), which C1's invariant (`EnvConf`) plus the
Γ↔ctx link (`CtxTyped`, `classify_of_tclsOf`) supply.

One more checked restriction is needed (`singleDefault`): LCNF's `selectAlt` takes the *first* `default`
alternative, ingest's `lowerAlts` keeps the *last*. Two `default`s make them diverge (`CexDefault`); Lean's
compiler never emits two, so ordinary programs are unaffected.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure

/-! ## Counter bumps (sibling `cases` alternatives) -/

/-- `c` is `ctx` with both counters raised (what `lowerAlts` hands each alternative). -/
def JBump (ctx c : IngestCtx) : Prop :=
  c = { ctx with nextVar := c.nextVar, nextJp := c.nextJp } ∧ ctx.nextVar ≤ c.nextVar ∧ ctx.nextJp ≤ c.nextJp

theorem JBump.refl (ctx : IngestCtx) : JBump ctx ctx := ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem JBump.wf {ctx c : IngestCtx} (hb : JBump ctx c) (hw : CtxWF ctx) : CtxWF c := by
  rw [hb.1]; exact bump_wf hw hb.2.1 hb.2.2

theorem JBump.vars {ctx c : IngestCtx} (hb : JBump ctx c) : c.vars = ctx.vars := by rw [hb.1]
theorem JBump.jps {ctx c : IngestCtx} (hb : JBump ctx c) : c.jps = ctx.jps := by rw [hb.1]

theorem JBump.next {ctx c cA : IngestCtx} (hb : JBump ctx c) (hg : Grows c cA) :
    JBump ctx { c with nextVar := cA.nextVar, nextJp := cA.nextJp } := by
  refine ⟨?_, Nat.le_trans hb.2.1 hg.2.1, Nat.le_trans hb.2.2 hg.2.2⟩
  rw [hb.1]

theorem VarAgreeEx.jbump {ctx c : IngestCtx} {S : List FVarId} {ρ : LEnv} {env : VarEnv} (hb : JBump ctx c)
    (hA : VarAgreeEx ctx S ρ env) : VarAgreeEx c S ρ env := VarAgreeEx.of_vars hb.vars hA

/-! ## One lowered alternative against the scrutinee -/

theorem scalarTy_beq_eq {a b : ScalarTy} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem scalarTy_bits_le (s : ScalarTy) : s.bits ≤ 64 := by cases s <;> decide

theorem altFor_match {sty : LNIRType} {v : Val} {h : Heap} {t : Nat} (env : VarEnv)
    (hc : valClsB v (lnirCls sty) = true) (ht : valTag h v = some t) {cidx : Nat}
    (hfit : ∀ s, sty = .scalar s → cidx < 2 ^ s.bits) (b' : LNIR0.Code) (L : List (LNIR0.Alt LNIR0.Code))
    (X : Option LNIR0.Code) :
    matchCases v h env (altFor sty cidx b' :: L) X =
      if cidx = t then some (env, b') else matchCases v h env L X := by
  cases sty with
  | scalar s =>
    have hlt := hfit s rfl
    cases v with
    | word s' b =>
      simp only [lnirCls, valClsB, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hs, hb⟩ := hc
      subst hs
      simp only [valTag, Option.some.injEq] at ht
      subst ht
      have hcl : s'.clamp (BitVec.ofNat 64 cidx) = BitVec.ofNat 64 cidx := clamp_ofNat_lt _ _ hlt
      simp only [altFor, matchCases, LNIR0.Lit.normalized, evalLit, hcl]
      have hss : (s' == s') = true := by cases s' <;> rfl
      rw [show (Val.word s' (BitVec.ofNat 64 cidx) == Val.word s' b) = (s' == s' && BitVec.ofNat 64 cidx == b)
        from rfl, hss, Bool.true_and]
      have h64 : cidx < 2 ^ 64 := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (scalarTy_bits_le s'))
      by_cases he : cidx = b.toNat
      · subst he; simp
      · have : (BitVec.ofNat 64 cidx == b) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro hh; apply he; rw [← hh]; simp [Nat.mod_eq_of_lt h64]
        simp [this, he]
    | _ => simp [lnirCls, valClsB] at hc
  | obj =>
    cases v with
    | imm n =>
      simp only [valTag, Option.some.injEq] at ht
      subst ht
      simp only [altFor, matchCases, List.isEmpty_nil, Bool.and_true]
      by_cases he : cidx = n
      · subst he; simp
      · have : (n == cidx) = false := by simpa using Ne.symm he
        simp [this, he]
    | ptr a =>
      simp only [valTag] at ht
      cases ho : h.lookup? a with
      | none => simp [ho] at ht
      | some o =>
        simp only [ho, Option.map_some, Option.some.injEq] at ht
        subst ht
        simp only [altFor, matchCases, ho, List.isEmpty_nil, Bool.and_self, ↓reduceIte]
        by_cases he : cidx = o.tag
        · subst he; simp
        · have : (o.tag == cidx) = false := by simpa using Ne.symm he
          simp [this, he]
    | _ => simp [lnirCls, valClsB] at hc
  | unit => cases v <;> simp [lnirCls, valClsB, valTag] at hc ht

/-! ## Walking `lowerAlts` -/

/-- The already-emitted alternatives all miss the scrutinee. -/
def AccFail (v : Val) (h : Heap) (env : VarEnv) (acc : List (LNIR0.Alt LNIR0.Code)) : Prop :=
  ∀ L X, matchCases v h env (acc ++ L) X = matchCases v h env L X

theorem AccFail.nil (v : Val) (h : Heap) (env : VarEnv) : AccFail v h env [] := fun _ _ => rfl

theorem AccFail.snoc {v : Val} {h : Heap} {env : VarEnv} {acc} (ha : AccFail v h env acc) {a : LNIR0.Alt LNIR0.Code}
    (hm : ∀ L X, matchCases v h env (a :: L) X = matchCases v h env L X) : AccFail v h env (acc ++ [a]) := by
  intro L X; rw [List.append_assoc, ha, List.singleton_append, hm]

/-- Constructor-alternative tags fit the scrutinee's ingest width. -/
def AltsFit (sty : LNIRType) (alts : List (Lean.Compiler.LCNF.Alt .impure)) : Prop :=
  ∀ s, sty = .scalar s → ∀ i k pf, Lean.Compiler.LCNF.Alt.ctorAlt i k pf ∈ alts → i.cidx < 2 ^ s.bits

theorem AltsFit.tail {sty a alts} (h : AltsFit sty (a :: alts)) : AltsFit sty alts :=
  fun s hs i k pf hm => h s hs i k pf (List.mem_cons_of_mem _ hm)

theorem lowerAlts_prefix {n : Nat} {sty : LNIRType} :
    ∀ (alts : List (Lean.Compiler.LCNF.Alt .impure)) (c : IngestCtx) (acc) (d) (r),
      lowerImpureCode.lowerAlts n sty alts c acc d = .ok r → ∃ L, r.1 = acc ++ L
  | [], c, acc, d, r, hl => by rw [lowerAlts_nil hl]; exact ⟨[], by simp⟩
  | .ctorAlt i body pf :: rest, c, acc, d, r, hl => by
    obtain ⟨b', cA, -, hr⟩ := lowerAlts_ctor_inv hl
    obtain ⟨L, hL⟩ := lowerAlts_prefix rest _ _ _ _ hr
    exact ⟨altFor sty i.cidx b' :: L, by rw [hL]; simp⟩
  | .default body :: rest, c, acc, d, r, hl => by
    obtain ⟨b', cA, -, hr⟩ := lowerAlts_default_inv hl
    exact lowerAlts_prefix rest _ _ _ _ hr

section Walk

variable {n : Nat} {sty : LNIRType} {v : Val} {h : Heap} {env : VarEnv} {t : Nat} {ctx : IngestCtx}

/-- A constructor alternative selected by LCNF is the first matching lowered alternative. -/
theorem lowerAlts_hit (hc : valClsB v (lnirCls sty) = true) (ht : valTag h v = some t) (hw : CtxWF ctx)
    {body : Lean.Compiler.LCNF.Code .impure} :
    ∀ (alts : List (Lean.Compiler.LCNF.Alt .impure)) (c : IngestCtx) (acc) (d) (r),
      lowerImpureCode.lowerAlts n sty alts c acc d = .ok r → JBump ctx c → AccFail v h env acc →
      AltsFit sty alts → findCtorAlt t alts = some body →
      ∃ ci b' cA, JBump ctx ci ∧ lowerImpureCode n ci body = .ok (b', cA) ∧
        ∀ X, matchCases v h env r.1 X = some (env, b')
  | [], _, _, _, _, _, _, _, _, hf => by simp [findCtorAlt] at hf
  | .ctorAlt i bd pf :: rest, c, acc, d, r, hl, hb, ha, hfit, hf => by
    obtain ⟨b', cA, hlb, hr⟩ := lowerAlts_ctor_inv hl
    have hfi : ∀ s, sty = .scalar s → i.cidx < 2 ^ s.bits :=
      fun s hs => hfit s hs i bd pf (List.mem_cons_self ..)
    simp only [findCtorAlt] at hf
    by_cases he : i.cidx = t
    · simp only [he, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      obtain ⟨L, hL⟩ := lowerAlts_prefix rest _ _ _ _ hr
      refine ⟨c, b', cA, hb, hlb, fun X => ?_⟩
      rw [hL, List.append_assoc, ha, List.singleton_append, altFor_match env hc ht hfi]
      simp [he]
    · have hne : (i.cidx == t) = false := by simpa using he
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hf
      have hg := lower_grows n c bd b' cA hlb (hb.wf hw)
      refine lowerAlts_hit hc ht hw rest _ _ d r hr (hb.next hg) (ha.snoc fun L X => ?_) hfit.tail hf
      rw [altFor_match env hc ht hfi]; simp [he]
  | .default bd :: rest, c, acc, d, r, hl, hb, ha, hfit, hf => by
    obtain ⟨b', cA, hlb, hr⟩ := lowerAlts_default_inv hl
    simp only [findCtorAlt] at hf
    have hg := lower_grows n c bd b' cA hlb (hb.wf hw)
    exact lowerAlts_hit hc ht hw rest _ acc _ r hr (hb.next hg) ha hfit.tail hf

/-- With no LCNF constructor alternative selected, every lowered alternative misses. -/
theorem lowerAlts_miss (hc : valClsB v (lnirCls sty) = true) (ht : valTag h v = some t) :
    ∀ (alts : List (Lean.Compiler.LCNF.Alt .impure)) (c : IngestCtx) (acc) (d) (r),
      lowerImpureCode.lowerAlts n sty alts c acc d = .ok r → AccFail v h env acc →
      AltsFit sty alts → findCtorAlt t alts = none → AccFail v h env r.1
  | [], _, _, _, r, hl, ha, _, _ => by rw [lowerAlts_nil hl]; exact ha
  | .ctorAlt i bd pf :: rest, c, acc, d, r, hl, ha, hfit, hf => by
    obtain ⟨b', cA, -, hr⟩ := lowerAlts_ctor_inv hl
    have hfi : ∀ s, sty = .scalar s → i.cidx < 2 ^ s.bits :=
      fun s hs => hfit s hs i bd pf (List.mem_cons_self ..)
    simp only [findCtorAlt] at hf
    by_cases he : i.cidx = t
    · simp [he] at hf
    · have hne : (i.cidx == t) = false := by simpa using he
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hf
      exact lowerAlts_miss hc ht rest _ _ d r hr (ha.snoc fun L X => by
        rw [altFor_match env hc ht hfi]; simp [he]) hfit.tail hf
  | .default bd :: rest, c, acc, d, r, hl, ha, hfit, hf => by
    obtain ⟨b', cA, -, hr⟩ := lowerAlts_default_inv hl
    simp only [findCtorAlt] at hf
    exact lowerAlts_miss hc ht rest _ acc _ r hr ha hfit.tail hf

end Walk

/-- Number of `default` alternatives. -/
def defCount : List (Lean.Compiler.LCNF.Alt .impure) → Nat
  | [] => 0
  | .default _ :: rest => defCount rest + 1
  | _ :: rest => defCount rest

theorem findDefault_none_of_defCount : ∀ {alts : List (Lean.Compiler.LCNF.Alt .impure)},
    defCount alts = 0 → findDefault alts = none
  | [], _ => rfl
  | .default _ :: _, h => by simp [defCount] at h
  | .ctorAlt _ _ _ :: rest, h => by
    simp only [defCount] at h; simp only [findDefault]; exact findDefault_none_of_defCount h

/-- With at most one `default`, ingest's (last) default is LCNF's (first) default. -/
theorem lowerAlts_default {n : Nat} {sty : LNIRType} {ctx : IngestCtx} (hw : CtxWF ctx) :
    ∀ (alts : List (Lean.Compiler.LCNF.Alt .impure)) (c : IngestCtx) (acc) (d) (r),
      lowerImpureCode.lowerAlts n sty alts c acc d = .ok r → JBump ctx c → defCount alts ≤ 1 →
      (findDefault alts = none → r.2.1 = d) ∧
      (∀ body, findDefault alts = some body →
        ∃ ci b' cA, JBump ctx ci ∧ lowerImpureCode n ci body = .ok (b', cA) ∧ r.2.1 = some b')
  | [], _, _, _, r, hl, _, _ => by rw [lowerAlts_nil hl]; exact ⟨fun _ => rfl, fun _ hf => by simp [findDefault] at hf⟩
  | .ctorAlt i bd pf :: rest, c, acc, d, r, hl, hb, hd => by
    obtain ⟨b', cA, hlb, hr⟩ := lowerAlts_ctor_inv hl
    have hg := lower_grows n c bd b' cA hlb (hb.wf hw)
    simp only [defCount] at hd
    simp only [findDefault]
    exact lowerAlts_default hw rest _ _ d r hr (hb.next hg) hd
  | .default bd :: rest, c, acc, d, r, hl, hb, hd => by
    obtain ⟨b', cA, hlb, hr⟩ := lowerAlts_default_inv hl
    have hg := lower_grows n c bd b' cA hlb (hb.wf hw)
    simp only [defCount] at hd
    have h0 : defCount rest = 0 := by omega
    have := (lowerAlts_default hw rest _ acc _ r hr (hb.next hg) (by omega)).1 (findDefault_none_of_defCount h0)
    simp only [findDefault, reduceCtorEq, false_implies, Option.some.injEq, forall_eq', true_and]
    exact ⟨c, b', cA, hb, hlb, this⟩

/-- Checked: every `cases` has at most one `default` alternative (`Bool`). -/
def singleDefault : Nat → Lean.Compiler.LCNF.Code .impure → Bool
  | 0, _ => false
  | fuel + 1, code =>
    match code with
    | .let _ k => singleDefault fuel k
    | .jp (.mk _ _ _ _ b) k => singleDefault fuel b && singleDefault fuel k
    | .cases (.mk _ _ _ alts) =>
      decide (defCount alts.toList ≤ 1) && alts.toList.all fun alt => singleDefault fuel alt.getCode
    | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k | .inc _ _ _ _ k
    | .dec _ _ _ _ _ k | .del _ k => singleDefault fuel k
    | .jmp _ _ | .return _ | .unreach _ => true
    | .fun .. => false

/-! ## The `cases` step -/

/-- **`cases` simulation step.** Given that the scrutinee value conforms to its ingest type
    (`hcls`, from `EnvConf` + `CtxTyped`), constructor tags fit a word scrutinee (`altFits`, checked by
    `typedAux`), and at most one `default` (`singleDefault`, checked), LCNF's selected alternative is
    the `LNIR0` branch `matchCases` picks; the IH for that body finishes. `P` must survive the counter
    bumps between sibling alternatives (`JBump`). -/
theorem simC_cases {P : IngestCtx → Prop} (hPj : ∀ c c', JBump c c' → P c → P c')
    {progN : ProgEnv} {jpsN : JPEnv} {S : List FVarId} {ρ : LEnv} {h : Heap}
    {tn : Lean.Name} {rt : Lean.Expr} {x : FVarId} {alts : Array (Lean.Compiler.LCNF.Alt .impure)}
    {body : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop} {v : Val} {t : Nat}
    (hx : ρ.lookup? x = some v) (hxS : x ∉ S) (ht : valTag h v = some t)
    (hsel : selectAlt t alts.toList = some body) (hdef : defCount alts.toList ≤ 1)
    (ih : SimIHP P progN jpsN S ρ h body Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hcls : ∀ vid ty, ctx.lookupVar? x = some (vid, ty) → valClsB v (lnirCls ty) = true)
    (hfit : ∀ vid ty, ctx.lookupVar? x = some (vid, ty) → AltsFit ty alts.toList)
    (hl : lowerImpureCode (n + 1) ctx (.cases (.mk tn rt x alts)) = .ok (c, ctx')) (hw : CtxWF ctx)
    (hp : P ctx) (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h c Q := by
  obtain ⟨sId, sTy, lnAlts, lnDef, hlk, hla, rfl⟩ := lower_cases_inv hl
  have hc := hcls _ _ hlk
  have hf := hfit _ _ hlk
  have hsv : env.lookup? sId = some v := hA.lookup hxS hx hlk
  unfold selectAlt at hsel
  cases hfc : findCtorAlt t alts.toList with
  | some bd =>
    rw [hfc] at hsel; cases hsel
    obtain ⟨ci, b', cA, hb, hlb, hm⟩ :=
      lowerAlts_hit (env := env) hc ht hw alts.toList ctx [] none _ hla (JBump.refl ctx) (AccFail.nil _ _ _) hf hfc
    exact .cases hsv (hm _) (ih n ci b' cA env hlb (hb.wf hw) (hPj _ _ hb hp) (hA.jbump hb))
  | none =>
    rw [hfc] at hsel
    have hmiss := lowerAlts_miss (env := env) hc ht alts.toList ctx [] none _ hla (AccFail.nil _ _ _) hf hfc
    obtain ⟨ci, b', cA, hb, hlb, hd⟩ :=
      (lowerAlts_default hw alts.toList ctx [] none _ hla (JBump.refl ctx) hdef).2 body hsel
    refine .cases hsv ?_ (ih n ci b' cA env hlb (hb.wf hw) (hPj _ _ hb hp) (hA.jbump hb))
    have := hmiss [] lnDef
    simp only [List.append_nil] at this
    simp only at hd
    rw [this, hd]; rfl

/-! ## The `box` steps -/

/-- **`box`, small** (`s.bits ≤ 32`): the source's ingest type is its declared word (`hsrc`). -/
theorem simC_boxSmall {P : IngestCtx → Prop} (hP : PClosed P) {progN : ProgEnv} {jpsN : JPEnv}
    {S : List FVarId} {ρ : LEnv} {h : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {ty : Lean.Expr} {y : FVarId} {s : ScalarTy} {b : BitVec 64}
    {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hv : d.value = .box ty y) (hbits : s.bits ≤ 32) (hyS : y ∉ S) (hy : ρ.lookup? y = some (.word s b))
    (ih : SimIHP P progN jpsN S (ρ.bind d.fvarId (.imm (s.clamp b).toNat)) h k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hsrc : ∀ vid t, ctx.lookupVar? y = some (vid, t) → t = .scalar s)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx')) (hw : CtxWF ctx) (hp : P ctx)
    (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h c Q := by
  cases hlk : ctx.lookupVar? y with
  | none =>
    exfalso
    obtain ⟨vid, t, hl', -⟩ := hA y _ hyS hy
    rw [hlk] at hl'; cases hl'
  | some p =>
    obtain ⟨srcId, t⟩ := p
    have ht := hsrc _ _ hlk
    subst ht
    obtain ⟨k', hk, rfl⟩ := lower_let_box_inv hv hlk hl
    simp only [hbits, ↓reduceIte]
    refine .letOp (argVals := [.word s b]) ?_ ?_
      (ih n _ _ _ _ hk (allocVar_wf hw _ _) (hP.alloc _ obj_ne_unit hp) (hA.bindV hw _ _ _))
    · simp [hA.lookup hyS hy hlk]
    · simp [evalPrimOp, hbits]

/-- **`box`, wide** (`32 < s.bits`): a `tag = 0` cell with one scalar slot, allocated identically. -/
theorem simC_boxWide {P : IngestCtx → Prop} (hP : PClosed P) {progN : ProgEnv} {jpsN : JPEnv}
    {S : List FVarId} {ρ : LEnv} {h h' : Heap}
    {d : Lean.Compiler.LCNF.LetDecl .impure} {ty : Lean.Expr} {y : FVarId} {s : ScalarTy} {b : BitVec 64}
    {v : Val} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hv : d.value = .box ty y) (hbits : 32 < s.bits) (hyS : y ∉ S) (hy : ρ.lookup? y = some (.word s b))
    (hal : heapAlloc h 0 [] [(s, s.clamp b)] = some (v, h'))
    (ih : SimIHP P progN jpsN S (ρ.bind d.fvarId v) h' k Q)
    (n : Nat) (ctx : IngestCtx) (c : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hsrc : ∀ vid t, ctx.lookupVar? y = some (vid, t) → t = .scalar s)
    (hl : lowerImpureCode (n + 1) ctx (.let d k) = .ok (c, ctx')) (hw : CtxWF ctx) (hp : P ctx)
    (hA : VarAgreeEx ctx S ρ env) : OmniEval progN env jpsN h c Q := by
  cases hlk : ctx.lookupVar? y with
  | none =>
    exfalso
    obtain ⟨vid, t, hl', -⟩ := hA y _ hyS hy
    rw [hlk] at hl'; cases hl'
  | some p =>
    obtain ⟨srcId, t⟩ := p
    have ht := hsrc _ _ hlk
    subst ht
    obtain ⟨k', hk, rfl⟩ := lower_let_box_inv hv hlk hl
    have hnb : ¬ s.bits ≤ 32 := by omega
    simp only [hnb, ↓reduceIte]
    refine .alloc (objVals := []) (scPairs := [(s, s.clamp b)]) rfl ?_ hal
      (ih n _ _ _ _ hk (allocVar_wf hw _ _) (hP.alloc _ obj_ne_unit hp) (hA.bindV hw _ _ _))
    simp [hA.lookup hyS hy hlk]

end LeanNative.Proofs.Ingest
