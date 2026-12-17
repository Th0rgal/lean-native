import LeanNative.Proofs.Ingest.IngestSimHeapCtor
import LeanNative.Proofs.Ingest.IngestRelLCNF

/-!
# Track C (stream C3): `reset` / `reuse` case for `ingest_sound` (`IngestSimHeapReset`)

Ingest lowers `let t := reset n y` to a copy of `y` (no heap effect) and the matching `reuse t …` to
`LNIR0`'s `.reuse` on `y`'s slot, which drops the old fields at reuse time. `LCNFEval` releases the
fields at `reset` time (`releaseFields`). For an *adjacent* exclusive `reset`/`reuse`
(`ResetDisciplined`'s window with no instruction in between) the two heaps meet again right after the
`reuse` (`reset_reuse_lcnf`), so the pair is one simulation step: `simH_resetReuseExcl`.

Dynamic side conditions it carries (not implied by `LCNFEval`'s rules, see the report in
`STREAMS-CHANGES.md`): the old cell's scalar area is the new constructor's zeroed area
(`o.scalars = ctorScalarArea c`), its tag already is `c.cidx` when `update = false`, and no new field is
the reused cell itself.
-/

namespace LeanNative.Proofs.Ingest

open Lean (FVarId)
open LeanNative.IR LeanNative.IR.LCNFIngest LeanNative.Semantics
open LeanNative.Semantics.LCNFImpure LeanNative.Semantics.Wave1Specs

/-- `releaseFields` only succeeds within the cell's object fields. -/
theorem releaseFields_le {h : Heap} {a : Addr} {o : HeapObj} (hlook : h.lookup? a = some o) (hrc : o.rc = 1) :
    ∀ (i : Nat) {h1 : Heap}, releaseFields h a i = some h1 → i ≤ o.objs.length
  | 0, _, _ => Nat.zero_le _
  | i + 1, h3, e => by
    simp only [releaseFields, Option.bind_eq_bind] at e
    cases e1 : releaseFields h a i with
    | none => rw [e1] at e; cases e
    | some h1 =>
      have hi := releaseFields_le hlook hrc i e1
      obtain ⟨hl1, -⟩ := releaseFields_erase hlook hrc i h1 hi e1
      rw [e1] at e
      simp only [Option.bind_some, hl1] at e
      refine Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hi (fun heq => ?_))
      have : (releasedObj o i).objs[i]? = none := by
        simp [releasedObj, heq]
      rw [this] at e
      cases e

theorem releaseFields_len {h hL : Heap} {a : Addr} {o : HeapObj} (hlook : h.lookup? a = some o) (hrc : o.rc = 1)
    {n : Nat} (hrel : releaseFields h a n = some hL) :
    ∃ oL, hL.lookup? a = some oL ∧ oL.objs.length = o.objs.length := by
  have hle := releaseFields_le hlook hrc n hrel
  obtain ⟨hl, -⟩ := releaseFields_erase hlook hrc n hL hle hrel
  exact ⟨_, hl, by simp [releasedObj]; omega⟩

theorem argVals_length {ρ : LEnv} {args : Array (Lean.Compiler.LCNF.Arg .impure)} {vs : List Val}
    (h : argVals ρ args = some vs) : vs.length = args.size := by
  rw [mapM_length_of_some args.toList h]; simp

/-- **Adjacent exclusive `reset` / in-place `reuse`** (`LCNFEval.resetExcl` then `reuseInPlace`). -/
theorem simH_resetReuseExcl {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h hL hL' : Heap}
    {dR dU : Lean.Compiler.LCNF.LetDecl .impure} {nR : Nat} {y : FVarId} {a : Addr} {o : HeapObj}
    {c : Lean.Compiler.LCNF.CtorInfo} {u : Bool} {args : Array (Lean.Compiler.LCNF.Arg .impure)}
    {vs : List Val} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    -- `resetExcl`
    (hvR : dR.value = .reset nR y) (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hrc : o.rc = 1) (hrel : releaseFields h a nR = some hL)
    -- `reuseInPlace` (the token `dR.fvarId` is bound to `.ptr a`)
    (hvU : dU.value = .reuse dR.fvarId c u args)
    (hvs : argVals (ρ.bind dR.fvarId (.ptr a)) args = some vs)
    (hreuse : reuseInPlace hL a c u vs = some hL')
    {P : IngestCtx → Prop} (hPc : HeapPClosed P) (ih : HeapIH P progN jpsN [] ((ρ.bind dR.fvarId (.ptr a)).bind dU.fvarId (.ptr a)) hL' k Q)
    -- static (`ResetDisciplined`: `info.size == n`, `args.size == n`, layout-compatible `c.ssize ≤ 1`)
    (hcs : c.size = nR) (hsz : args.size = nR) (hss : c.ssize ≤ 1)
    -- dynamic
    (hsc : o.scalars = ctorScalarArea c) (htag : (if u then c.cidx else o.tag) = c.cidx)
    (n : Nat) (ctx : IngestCtx) (cd : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let dR (.let dU k)) = .ok (cd, ctx')) (hw : CtxWF ctx)
    (hP : P ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h cd Q := by
  obtain ⟨srcId, sty, k1, hlk, hk1, rfl⟩ := lower_let_reset_inv hvR hl
  cases n with
  | zero => exact absurd hk1 (lower_zero _ _ _)
  | succ n =>
  obtain ⟨slotId, ov, sv, ctx1, wrap, k', hslot, hc, hk, rfl⟩ := lower_let_reuse_inv hvU hk1
  have hslot' : slotId = srcId := by
    simp [IngestCtx.lookupResetSlot?, IngestCtx.recordReset, fvarId_beq_self] at hslot
    exact hslot.symm
  subst hslot'
  have hsrc : env.lookup? slotId = some (.ptr a) := hA.lookup hy hlk
  have hslt : slotId < ctx.nextVar := hw.1 _ (lookupVar_mem hlk)
  -- the copy
  have hwfa : valWellFormed h (.ptr a) = true := by simp [valWellFormed, Heap.isLive, ha]
  refine .letOp (argVals := [.ptr a]) (v := .ptr a) (by simp [hsrc]) (by simp [evalPrimOp, hwfa]) ?_
  -- context after the `reset`
  have hwR : CtxWF ((ctx.allocVar dR.fvarId .obj).2.recordReset dR.fvarId slotId) :=
    recordReset_wf (allocVar_wf hw _ _) _ _
  have hAR : VarAgree ((ctx.allocVar dR.fvarId .obj).2.recordReset dR.fvarId slotId)
      (ρ.bind dR.fvarId (.ptr a)) (env.bind ctx.nextVar (.ptr a)) := hA.bind hw _ _ _
  have hlen : vs.length = c.size := by rw [argVals_length hvs, hsz, hcs]
  have hw1 : CtxWF ctx1 := (ctorFields_bump hc).wf hwR
  -- `nR` is the cell's arity
  obtain ⟨oL, hoL, hoLlen⟩ := releaseFields_len ha hrc hrel
  have hn : nR = o.objs.length := by
    simp only [reuseInPlace, hoL, Option.bind_eq_bind, Option.bind_some] at hreuse
    split at hreuse
    · rename_i hc'
      simp only [Bool.and_eq_true, beq_iff_eq] at hc'
      rw [← hoLlen, ← hc'.1.2, hlen, hcs]
    · cases hreuse
  have hR := reset_reuse_lcnf ha hrc hn hrel hreuse hsc htag
  refine ctorFields_sim hc hwR hAR hvs hlen hss (fun env1 hA1 hF hm hsc' => ?_)
  have hslot1 : env1.lookup? slotId = some (.ptr a) := by
    rw [hF slotId (Nat.lt_succ_of_lt hslt), venv_lookup_bind_ne _ _ (Nat.ne_of_lt hslt), hsrc]
  exact .reuse hslot1 hm hsc' hR (ih n _ _ _ _ hk (allocVar_wf hw1 _ _)
    (hPc.2.2.2 _ _ _ (by simp) (hPc.2.1 _ _ (ctorFields_bump hc) (hPc.2.2.1 _ _ _ (hPc.2.2.2 _ _ _ (by simp) hP))))
    (varAgreeEx_nil.2 (hA1.bind hw1 _ _ _)))

/-! ## The `dec t 1` consumer (`ResetDisciplined`'s second exit) -/

theorem decList_append (fuel : Nat) : ∀ (xs ys : List Val) (h : Heap),
    heapRcDecList fuel h (xs ++ ys) = (heapRcDecList fuel h xs).bind fun h' => heapRcDecList fuel h' ys
  | [], ys, h => by simp [heapRcDecList]
  | x :: xs, ys, h => by
    simp only [List.cons_append, heapRcDecList, Option.bind_eq_bind]
    cases heapRcDecAux fuel h x 1 with
    | none => rfl
    | some h1 => simp only [Option.bind_some]; exact decList_append fuel xs ys h1

theorem decList_replicate_imm0 (fuel : Nat) (h : Heap) : ∀ (n : Nat),
    heapRcDecList fuel h (List.replicate n (Val.imm 0)) = some h
  | 0 => by simp [heapRcDecList]
  | n + 1 => by
    simp only [List.replicate_succ, heapRcDecList, Option.bind_eq_bind]
    cases fuel <;> simp only [heapRcDecAux, Option.bind_some, decList_replicate_imm0 _ h n]

/-- **`reset` then `dec t 1`** against `LCNFEval` (`releaseFields`, then freeing the released cell)
    is `LNIR0`'s single `heapRcDec` of the un-released cell (ingest lowers the `reset` to a copy). -/
theorem reset_dec_lcnf {h hL h2 : Heap} {a : Addr} {o : HeapObj} {n : Nat}
    (hlook : h.lookup? a = some o) (hrc : o.rc = 1) (hrel : releaseFields h a n = some hL)
    (hdec : heapRcDec hL (.ptr a) 1 = some h2) : heapRcDec h (.ptr a) 1 = some h2 := by
  have hle := releaseFields_le hlook hrc n hrel
  obtain ⟨hl, hd⟩ := releaseFields_erase hlook hrc n hL hle hrel
  -- the LCNF free of the released cell
  have hLpos := LeanNative.Proofs.Passes.HeapRename.eraseCell_length_lt hl
  simp only [heapRcDec] at hdec
  obtain ⟨L, hL1⟩ : ∃ L, hL.cells.length = L + 1 := ⟨hL.cells.length - 1, by omega⟩
  rw [hL1] at hdec
  simp only [heapRcDecAux, hl, Option.bind_eq_bind, Option.bind_some, releasedObj,
    show (o.rc < 1) = False from by simp [hrc], show (1 < o.rc) = False from by simp [hrc],
    ite_false] at hdec
  rw [decList_append, decList_replicate_imm0, Option.bind_some] at hdec
  -- the LNIR0 free of the original cell
  have hpos := LeanNative.Proofs.Passes.HeapRename.eraseCell_length_lt hlook
  simp only [heapRcDec]
  obtain ⟨H, hH⟩ : ∃ H, h.cells.length = H + 1 := ⟨h.cells.length - 1, by omega⟩
  rw [hH]
  simp only [heapRcDecAux, hlook, Option.bind_eq_bind, Option.bind_some,
    show (o.rc < 1) = False from by simp [hrc], show (1 < o.rc) = False from by simp [hrc], ite_false]
  rw [← List.take_append_drop n o.objs, decList_append,
    LeanNative.Proofs.Passes.HeapRename.heapRcDecList_fuel _ hd H (by omega), Option.bind_some]
  have hlenE : (hL.eraseCell a).cells.length ≤ H := by
    have := LeanNative.Proofs.Passes.HeapRename.heapRcDecList_length_le _ hd
    omega
  exact LeanNative.Proofs.Passes.HeapRename.heapRcDecList_fuel _ hdec H hlenE

/-- **Adjacent exclusive `reset` / `dec t 1`** (`LCNFEval.resetExcl` then `dec`): one simulation step
    (`reset_dec_lcnf`). -/
theorem simH_resetDecExcl {progN : ProgEnv} {jpsN : JPEnv} {ρ : LEnv} {h hL h2 : Heap}
    {dR : Lean.Compiler.LCNF.LetDecl .impure} {nR : Nat} {y : FVarId} {a : Addr} {o : HeapObj}
    {chk : Bool} {k : Lean.Compiler.LCNF.Code .impure} {Q : Val → Heap → Prop}
    (hvR : dR.value = .reset nR y) (hy : ρ.lookup? y = some (.ptr a)) (ha : h.lookup? a = some o)
    (hrc : o.rc = 1) (hrel : releaseFields h a nR = some hL)
    (hdec : heapRcDec hL (.ptr a) 1 = some h2)
    {P : IngestCtx → Prop} (hPc : HeapPClosed P) (ih : HeapIH P progN jpsN [] (ρ.bind dR.fvarId (.ptr a)) h2 k Q)
    (n : Nat) (ctx : IngestCtx) (cd : LNIR0.Code) (ctx' : IngestCtx) (env : VarEnv)
    (hl : lowerImpureCode (n + 1) ctx (.let dR (.dec dR.fvarId 1 chk false none k)) = .ok (cd, ctx'))
    (hw : CtxWF ctx) (hP : P ctx) (hA : VarAgree ctx ρ env) : OmniEval progN env jpsN h cd Q := by
  obtain ⟨srcId, sty, k1, hlk, hk1, rfl⟩ := lower_let_reset_inv hvR hl
  cases n with
  | zero => exact absurd hk1 (lower_zero _ _ _)
  | succ n =>
  obtain ⟨vid, ty, k', hlv, hk, rfl⟩ := lower_dec_inv hk1
  have hvid : vid = ctx.nextVar := by
    simp [IngestCtx.recordReset, IngestCtx.allocVar, IngestCtx.lookupVar?, fvarId_beq_self] at hlv
    exact hlv.1.symm
  subst hvid
  have hsrc : env.lookup? srcId = some (.ptr a) := hA.lookup hy hlk
  have hwfa : valWellFormed h (.ptr a) = true := by simp [valWellFormed, Heap.isLive, ha]
  refine .letOp (argVals := [.ptr a]) (v := .ptr a) (by simp [hsrc]) (by simp [evalPrimOp, hwfa]) ?_
  refine .rcDec (venv_lookup_bind_self _ _ _) (reset_dec_lcnf ha hrc hrel hdec) ?_
  exact ih n _ _ _ _ hk (recordReset_wf (allocVar_wf hw _ _) _ _)
    (hPc.2.2.1 _ _ _ (hPc.2.2.2 _ _ _ (by simp) hP)) (varAgreeEx_nil.2 (hA.bind hw _ _ _))

end LeanNative.Proofs.Ingest
