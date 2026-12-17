import LeanNative.Semantics.Wave4ClosureSpecs

/-!
# Wave 4 Part 4A: Fuel-Bounded Closure Application (`ClosureApplyProofs`)

`Wave4ApplyFuel` indexes the Wave 1 `ClosureApplySpec` by a fuel bound. Over-application is the
only recursive rule and both of its recursive calls run at `fuel - 1`, so every `Wave4ApplyFuel`
derivation is a finite tree. Fuel is an upper bound on `supplied.length`.

1. `wave4ApplyFuel_sound`: erasing the fuel is sound on every input.
2. `wave4ApplyFuel_complete`: rebuilding it at any bound `supplied.length ≤ fuel` is complete.
   `wave4ApplyShim` therefore agrees with `ClosureApplySpec` on every argument list within
   `maxApplyArgs = 16` and is uninhabited beyond the sixteen registered forwarders.
3. `closure_apply_omni_correct`: the tag-245 `HeapObj` operational oracle agrees with
   `Wave1Specs.ClosureApplySpec` under the cap, and is fail-closed beyond it.
4. Positive witnesses for `wave4ApplyShim`: under-application, exact saturation, and
   over-application all derive at the fuel the oracle supplies.
5. Negative mutants over the oracle: `arityOffByOneApplyMutant` (the arity boundary is shifted
   by one), `droppedCaptureApplyMutant` (one capture is never bound), and
   `overApplyTailDropMutant` (the over-application tail is discarded) are each refuted on the
   corresponding witness.
-/

namespace LeanNative.Proofs.Lowering.ClosureApply

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Semantics.Wave1Specs
open LeanNative.Semantics.Wave4Specs

/-! ## 1. Fuel erasure and rebuilding -/

/-- Fuel bounds the argument count from above. -/
theorem wave4ApplyFuel_length {prog : ProgEnv} :
    ∀ {fuel clVal supplied h Q},
      Wave4ApplyFuel prog fuel clVal supplied h Q → supplied.length ≤ fuel := by
  intro fuel clVal supplied h Q hW
  induction hW with
  | under hlen _ => exact hlen
  | exact hlen _ => exact hlen
  | over hlen _ _ _ _ _ _ _ _ _ _ => exact hlen

/-- Erasing the fuel is sound: every `Wave4ApplyFuel` derivation is a `ClosureApplySpec`
derivation on the same input. -/
theorem wave4ApplyFuel_sound {prog : ProgEnv} :
    ∀ {fuel clVal supplied h Q},
      Wave4ApplyFuel prog fuel clVal supplied h Q → ClosureApplySpec prog clVal supplied h Q := by
  intro fuel clVal supplied h Q hW
  induction hW with
  | under hlen hne hwf hcl hl ho hlt hi hd hal hq =>
    exact ClosureApplySpec.under hne hwf hcl hl ho hlt hi hd hal hq
  | exact hlen hne hwf hcl hl ho heq hi hd hD hlenp hB hE =>
    exact ClosureApplySpec.exact hne hwf hcl hl ho heq hi hd hD hlenp hB hE
  | over hlen hne hwf hcl hl ho hgt hFirst hRest ihFirst ihRest =>
    exact ClosureApplySpec.over hne hwf hcl hl ho hgt ihFirst
      (fun v hMid hQ => ihRest v hMid hQ)

/-- Rebuilding the fuel is complete: `ClosureApplySpec` at arguments whose length fits under
`fuel` gives `Wave4ApplyFuel` at `fuel`. -/
theorem wave4ApplyFuel_complete {prog : ProgEnv} :
    ∀ {clVal supplied h Q},
      ClosureApplySpec prog clVal supplied h Q →
      ∀ fuel, supplied.length ≤ fuel → Wave4ApplyFuel prog fuel clVal supplied h Q := by
  intro clVal supplied h Q hS
  induction hS with
  | under hne hwf hcl hl ho hlt hi hd hal hq =>
    intro fuel hlen
    exact Wave4ApplyFuel.under hlen hne hwf hcl hl ho hlt hi hd hal hq
  | exact hne hwf hcl hl ho heq hi hd hD hlenp hB hE =>
    intro fuel hlen
    exact Wave4ApplyFuel.exact hlen hne hwf hcl hl ho heq hi hd hD hlenp hB hE
  | @over clVal supplied h Q Qmid a o fnIdx arity hne hwf hcl hl ho hgt hFirst hRest ihFirst ihRest =>
    intro fuel hlen
    have hArityLt : o.objs.length < arity := ho.2.2.2.1
    have hTakeLen : (supplied.take (arity - o.objs.length)).length = arity - o.objs.length := by
      rw [List.length_take]
      omega
    match fuel with
    | 0 =>
      have : supplied.length = 0 := Nat.le_zero.mp hlen
      cases supplied with
      | nil => cases hne rfl
      | cons _ _ => simp at this
    | f + 1 =>
      have hfirstLen : (supplied.take (arity - o.objs.length)).length ≤ f := by
        rw [hTakeLen]; omega
      have hrestLen : ∀ vMid hMid, Qmid vMid hMid →
          (supplied.drop (arity - o.objs.length)).length ≤ f := by
        intro vMid hMid hQ
        rw [List.length_drop]
        rw [hTakeLen] at hfirstLen
        omega
      exact Wave4ApplyFuel.over hlen hne hwf hcl hl ho hgt
        (ihFirst f hfirstLen)
        (fun v hMid hQ => ihRest v hMid hQ f (hrestLen v hMid hQ))

/-- Exact characterisation of the fuel relation: `Wave4ApplyFuel` at `fuel` holds exactly for
`ClosureApplySpec` inputs whose argument list length is at most `fuel`. -/
theorem wave4ApplyFuel_iff (prog : ProgEnv) (fuel : Nat) (clVal : Val) (supplied : List Val)
    (h : Heap) (Q : Val → Heap → Prop) :
    Wave4ApplyFuel prog fuel clVal supplied h Q ↔
      supplied.length ≤ fuel ∧ ClosureApplySpec prog clVal supplied h Q :=
  ⟨fun hW => ⟨wave4ApplyFuel_length hW, wave4ApplyFuel_sound hW⟩,
   fun ⟨hlen, hS⟩ => wave4ApplyFuel_complete hS fuel hlen⟩

/-! ## 2. The oracle, positive witnesses, and fail-closed cap -/

/-- The oracle `wave4ApplyShim` agrees with `ClosureApplySpec` exactly on the arguments the
sixteen registered forwarders can pass (`supplied.length ≤ 16`). Beyond the cap it is
uninhabited (fail-closed). -/
theorem wave4ApplyShim_iff (prog : ProgEnv) (clVal : Val) (supplied : List Val) (h : Heap)
    (Q : Val → Heap → Prop) :
    wave4ApplyShim prog clVal supplied h Q ↔
      supplied.length ≤ maxApplyArgs ∧ ClosureApplySpec prog clVal supplied h Q := by
  unfold wave4ApplyShim
  rw [wave4ApplyFuel_iff]
  exact ⟨fun ⟨hcap, _, hS⟩ => ⟨hcap, hS⟩, fun ⟨hcap, hS⟩ => ⟨hcap, Nat.le_refl _, hS⟩⟩

/-- `wave4ApplyShim` is uninhabited above the arity cap. -/
theorem wave4ApplyShim_rejects_over_cap (prog : ProgEnv) (clVal : Val) (supplied : List Val)
    (h : Heap) (Q : Val → Heap → Prop) (hlen : maxApplyArgs < supplied.length) :
    ¬ wave4ApplyShim prog clVal supplied h Q :=
  fun hSh => Nat.not_le_of_gt hlen hSh.1

/-- The shim is a valid candidate on the capped domain: for every input the sixteen forwarders
can carry it matches `ClosureApplySpec`, and beyond the cap it is uninhabited. -/
theorem closure_apply_omni_correct (prog : ProgEnv) (clVal : Val) (supplied : List Val)
    (h : Heap) (Q : Val → Heap → Prop) (hcap : supplied.length ≤ maxApplyArgs) :
    wave4ApplyShim prog clVal supplied h Q ↔ ClosureApplySpec prog clVal supplied h Q := by
  rw [wave4ApplyShim_iff]
  exact ⟨fun h => h.2, fun hS => ⟨hcap, hS⟩⟩

/-- The full contract shape: `wave4ApplyShim` agrees with `ClosureApplySpec` exactly on the
capped inputs and is false on every over-cap input. -/
theorem wave4ApplyShim_contract :
    (∀ prog clVal supplied h Q, supplied.length ≤ maxApplyArgs →
      (wave4ApplyShim prog clVal supplied h Q ↔ ClosureApplySpec prog clVal supplied h Q)) ∧
    (∀ prog clVal supplied h Q, maxApplyArgs < supplied.length →
      ¬ wave4ApplyShim prog clVal supplied h Q) :=
  ⟨fun prog clVal supplied h Q hcap => closure_apply_omni_correct prog clVal supplied h Q hcap,
   fun prog clVal supplied h Q hlen => wave4ApplyShim_rejects_over_cap prog clVal supplied h Q hlen⟩

/-! ### Positive witnesses: under, exact, over -/

/-- Under-application: the empty-capture closure at 0 (`fnIdx = 3`, `arity = 2`) applied to one
supplied value `.ptr 1` allocates a new closure at 2 capturing `[.ptr 1]`. -/
theorem wave4ApplyShim_underPosWitness :
    wave4ApplyShim {} (Val.ptr 0) [Val.ptr 1] underHeap
      (fun v h => v = Val.ptr 2 ∧ h = underAfter) := by
  obtain ⟨hInc, hDec, hAlloc⟩ := closure_under_steps
  refine ⟨by decide, ?_⟩
  exact Wave4ApplyFuel.under (fuel := 1) (hInc := underHeap) (hDec := underHeap.eraseCell 0)
    (v := Val.ptr 2) (h' := underAfter)
    (by decide) (by decide) (by decide) rfl rfl
    ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide) hInc hDec hAlloc
    ⟨rfl, rfl⟩

/-- Exact saturation: the arity-1 closure `idDecl` applied to `.imm 8` runs its body, which
allocates the arity-2 closure at 1 capturing `.imm 8` (one fixed slot left), and returns
`.ptr 1`. -/
theorem wave4ApplyShim_exactPosWitness :
    wave4ApplyShim overProg (Val.ptr 0) [Val.imm 8] overHeap
      (fun v h => v = Val.ptr 1 ∧ h = satResult) := by
  obtain ⟨hInc, hDec, hBind, hDecl⟩ := closure_sat_steps
  refine ⟨by decide, ?_⟩
  exact Wave4ApplyFuel.exact (fuel := 1) (hInc := overHeap) (hDec := overMid) (d := idDecl)
    (calleeEnv := [(0, Val.imm 8)])
    (by decide) (by decide) (by decide) rfl rfl
    ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide) hInc hDec hDecl rfl
    hBind
    (by
      show OmniEval overProg [(0, Val.imm 8)] [] overMid idBody _
      simp only [idBody]
      exact OmniEval.letLit
        (OmniEval.letLit
          (OmniEval.alloc
            (env := satEnv)
            (dst := 1) (tag := closureTag) (objs := [0]) (scalars := [(2, .i64), (3, .i64)])
            (objVals := [Val.imm 8]) (scPairs := closureScalars 1 2)
            (v := Val.ptr 1) (h := overMid) (h' := satResult)
            sat_objs sat_scalars sat_alloc
            (OmniEval.ret (x := 1) (v := Val.ptr 1) (h := satResult)
              sat_ret_lookup (by decide) (And.intro rfl rfl)))))

/-- Over-application: the empty-capture arity-1 closure at 0 applied to two arguments
`[.imm 8, .imm 9]` saturates on `.imm 8` via `idDecl` (returning `.ptr 1` at `satResult`),
then applies `.ptr 1` to the tail `.imm 9` via `chainDecl` (returning `.imm 9` at
`chainAfter`). Fuel 2 covers the nested `over` step plus the inner `exact`. -/
theorem wave4ApplyShim_overPosWitness :
    wave4ApplyShim overProg (Val.ptr 0) [Val.imm 8, Val.imm 9] overHeap
      (fun v h => v = Val.imm 9 ∧ h = chainAfter) := by
  obtain ⟨hInc2, hDec2, hDecl2, hBind2⟩ := closure_over_chain
  refine ⟨by decide, ?_⟩
  exact Wave4ApplyFuel.over (fuel := 2) (a := 0)
    (o := HeapObj.mk 1 closureTag [] (closureScalars 0 1))
    (fnIdx := 0) (arity := 1)
    (Qmid := fun v h => v = Val.ptr 1 ∧ h = satResult)
    (by decide) (by decide) (by decide) rfl rfl
    ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide)
    (by
      obtain ⟨hInc, hDec, hBind, hDecl⟩ := closure_sat_steps
      exact Wave4ApplyFuel.exact (fuel := 1) (hInc := overHeap) (hDec := overMid) (d := idDecl)
        (calleeEnv := [(0, Val.imm 8)])
        (by decide) (by decide) (by decide) rfl rfl
        ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide) hInc hDec hDecl rfl
        hBind
        (by
          show OmniEval overProg [(0, Val.imm 8)] [] overMid idBody _
          simp only [idBody]
          exact OmniEval.letLit
            (OmniEval.letLit
              (OmniEval.alloc
                (env := satEnv)
                (dst := 1) (tag := closureTag) (objs := [0]) (scalars := [(2, .i64), (3, .i64)])
                (objVals := [Val.imm 8]) (scPairs := closureScalars 1 2)
                (v := Val.ptr 1) (h := overMid) (h' := satResult)
                sat_objs sat_scalars sat_alloc
                (OmniEval.ret (x := 1) (v := Val.ptr 1) (h := satResult)
                  sat_ret_lookup (by decide) (And.intro rfl rfl))))))
    (by
      rintro v hMid ⟨rfl, rfl⟩
      exact Wave4ApplyFuel.exact (fuel := 1) (hInc := satResult) (hDec := chainAfter)
        (d := chainDecl) (calleeEnv := [(1, Val.imm 9), (0, Val.imm 8)])
        (by decide) (by decide) (by decide) rfl rfl
        ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide) hInc2 hDec2 hDecl2
        (by decide) hBind2
        (OmniEval.ret (x := 1) (v := Val.imm 9) (env := [(1, Val.imm 9), (0, Val.imm 8)])
          (h := chainAfter) (by simp [VarEnv.lookup?]) (by decide) ⟨rfl, rfl⟩))

/-! ### Negative mutants over the oracle -/

/-- Corrupt only the arity word before dispatch, preserving the code index. -/
def arityOffByOneApplyMutant (prog : ProgEnv) (clVal : Val) (supplied : List Val) (h : Heap)
    (Q : Val → Heap → Prop) : Prop :=
  ∃ a o f n, clVal = .ptr a ∧ h.lookup? a = some o ∧ closureObj o f n ∧
    wave4ApplyShim prog clVal supplied (h.writeCell a { o with scalars := closureScalars f (n+1) }) Q

/-- Both damaged cells force under-application. Invert that rule once. -/
private theorem under_only {prog : ProgEnv} {a : Addr} {o : HeapObj} {f n : Nat}
    {h : Heap} {xs : List Val} {Q : Val → Heap → Prop}
    (hl : h.lookup? a = some o) (ho : closureObj o f n) (lt : o.objs.length + xs.length < n)
    (hs : wave4ApplyShim prog (.ptr a) xs h Q) :
    ∃ hi hd v h', heapIncEach h o.objs = some hi ∧ heapRcDec hi (.ptr a) 1 = some hd ∧
      allocClosure hd f n (o.objs ++ xs) = some (v, h') ∧ Q v h' := by
  cases hs.2 with
  | under _ _ _ hc hl' ho' _ hi hd ha hq =>
    cases hc; rw [hl] at hl'; cases hl'
    obtain ⟨rfl, rfl⟩ := closureObj_header_unique ho' ho
    exact ⟨_, _, _, _, hi, hd, ha, hq⟩
  | exact _ _ _ hc hl' ho' he =>
    cases hc; rw [hl] at hl'; cases hl'
    obtain ⟨_, rfl⟩ := closureObj_header_unique ho' ho
    exact absurd he (Nat.ne_of_lt lt)
  | over _ _ _ hc hl' ho' hg =>
    cases hc; rw [hl] at hl'; cases hl'
    obtain ⟨_, rfl⟩ := closureObj_header_unique ho' ho
    exact absurd hg (Nat.not_lt_of_ge (Nat.le_of_lt lt))

theorem arityOffByOneApplyMutant_refuted :
    ¬ arityOffByOneApplyMutant overProg (Val.ptr 0) [Val.imm 8] overHeap
      (fun v h => v = Val.ptr 1 ∧ h = satResult) := by
  rintro ⟨a, o, fIdx, arity, hcl, hl, ho, hs⟩
  cases hcl
  rw [show overHeap.lookup? 0 = some
      { rc := 1, tag := closureTag, objs := [], scalars := closureScalars 0 1 } from rfl] at hl
  cases hl
  obtain ⟨rfl, rfl⟩ := closureObj_header_unique (f2 := 0) (a2 := 1) ho
    ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩
  let bad : HeapObj := ⟨1, closureTag, [], closureScalars 0 2⟩
  obtain ⟨hi, hd, _, _, hiEq, hdEq, ha, rfl, rfl⟩ := under_only (o := bad) (f := 0) (n := 2)
    rfl ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide) hs
  cases Option.some.inj (show some (overHeap.writeCell 0 bad) = some hi from hiEq)
  rw [show heapRcDec (overHeap.writeCell 0 bad) (.ptr 0) 1 = some overMid by
    simp [bad, heapRcDec, heapRcDecAux, heapRcDecList, Heap.writeCell, Heap.lookup?,
      Heap.eraseCell, overHeap, overMid]] at hdEq
  cases hdEq
  exact absurd ha (by decide)

/-- Drop the first captured argument before dispatch. -/
def droppedCaptureApplyMutant (prog : ProgEnv) (clVal : Val) (supplied : List Val) (h : Heap)
    (Q : Val → Heap → Prop) : Prop :=
  ∃ a o, clVal = .ptr a ∧ h.lookup? a = some o ∧
    wave4ApplyShim prog clVal supplied (h.writeCell a { o with objs := o.objs.drop 1 }) Q

/-- The damaged closure returns a pointer instead of the second argument. -/
theorem droppedCaptureApplyMutant_refuted :
    ¬ droppedCaptureApplyMutant overProg (Val.ptr 1) [Val.imm 9] satResult
      (fun v h => v = Val.imm 9 ∧ h = { cells := [], nextAddr := 2 }) := by
  rintro ⟨a, o, hcl, hl, hs⟩
  cases hcl; rw [satResult_closure.1] at hl; cases hl
  let bad : HeapObj := ⟨1, closureTag, [], closureScalars 1 2⟩
  obtain ⟨hi, hd, _, _, hiEq, hdEq, ha, rfl, rfl⟩ := under_only (o := bad) (f := 1) (n := 2)
    rfl ⟨rfl, rfl, by decide, by decide, by decide, by decide⟩ (by decide) hs
  cases Option.some.inj (show some (satResult.writeCell 1 bad) = some hi from hiEq)
  rw [show heapRcDec (satResult.writeCell 1 bad) (.ptr 1) 1 = some chainAfter by
    simp [bad, heapRcDec, heapRcDecAux, heapRcDecList, Heap.writeCell, Heap.lookup?,
      Heap.eraseCell, satResult, chainAfter]] at hdEq
  cases hdEq
  exact absurd ha (by decide)

/-- Mutant 3: over-apply tail drop. The over-application step saturates on the head but never
applies the saturation result to the remaining arguments: the whole postcondition `Q` is
attached to the saturating first half alone. -/
def overApplyTailDropMutant (prog : ProgEnv) (clVal : Val) (supplied : List Val) (h : Heap)
    (Q : Val → Heap → Prop) : Prop :=
  ∃ a o fnIdx arity,
    supplied ≠ [] ∧ supplied.all (valWellFormed h) = true ∧ clVal = .ptr a ∧
    h.lookup? a = some o ∧ closureObj o fnIdx arity ∧
    arity < o.objs.length + supplied.length ∧
    Wave4ApplyFuel prog (supplied.length - 1) clVal
      (supplied.take (arity - o.objs.length)) h Q

/-- Refutation on the over-application witness: the saturating half on `[.imm 8, .imm 9]` takes
`[.imm 8]` and ends at `.ptr 1` at `satResult`, which fails the whole-list postcondition
`v = .imm 9 ∧ h = chainAfter` when `chainDecl` would return `.imm 9`. -/
theorem overApplyTailDropMutant_refuted :
    ¬ overApplyTailDropMutant overProg (Val.ptr 0) [Val.imm 8, Val.imm 9] overHeap
      (fun v h => v = .imm 9 ∧ h = chainAfter) := by
  rintro ⟨a, o, fIdx, arity, hne, hwf, hcl, hl, ho, hlt, hHalf⟩
  cases hcl
  rw [show overHeap.lookup? 0 = some
      { rc := 1, tag := closureTag, objs := [], scalars := closureScalars 0 1 } from rfl] at hl
  cases hl
  have har : arity = 1 := by
    have hsc := ho.2.1
    simp only [closureScalars, List.cons.injEq, and_true, Prod.mk.injEq, true_and] at hsc
    have hlt64 : arity < 2 ^ 64 := ho.2.2.2.2.2
    have h := congrArg BitVec.toNat hsc.2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
    omega
  rw [har] at hlt
  simp only [List.length_cons, List.length_nil] at hlt
  have hHalf' : Wave4ApplyFuel overProg 1 (Val.ptr 0) [Val.imm 8] overHeap
      (fun v h => v = .imm 9 ∧ h = chainAfter) := by
    have hspec : List.take arity [Val.imm 8, Val.imm 9] = [Val.imm 8] := by
      rw [har]; rfl
    have hHalf''' : Wave4ApplyFuel overProg 1 (Val.ptr 0) [Val.imm 8] overHeap
        (fun v h => v = .imm 9 ∧ h = chainAfter) := by
      have hsz : ([Val.imm 8, Val.imm 9] : List Val).length - 1 = 1 := rfl
      rw [hsz] at hHalf
      rw [show (arity - ({ rc := 1, tag := closureTag, objs := [], scalars := closureScalars 0 1 } : HeapObj).objs.length) = arity from rfl] at hHalf
      rw [hspec] at hHalf
      exact hHalf
    exact hHalf'''
  cases hHalf' with
  | @exact fuel clVal supplied h Q a o cIdx cAr hInc hDec d calleeEnv hsz hne1 hwf1 hcl1 hl1 ho1 heq1 hi hd hD1 hlen1 hB hE =>
    have hclb : a = 0 := by cases hcl1; rfl
    rw [hclb] at hl1
    rw [show overHeap.lookup? 0 = some
        { rc := 1, tag := closureTag, objs := [], scalars := closureScalars 0 1 } from rfl] at hl1
    cases hl1
    have hcAr : cAr = 1 := by
      have hsc := ho1.2.1
      have h2 : (1#64 : BitVec 64) = BitVec.ofNat 64 cAr := by
        have := hsc
        simp [closureScalars] at this
        exact this.2
      have hlt64 : cAr < 2 ^ 64 := ho1.2.2.2.2.2
      have := congrArg BitVec.toNat h2
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    have hfn : cIdx = 0 := by
      rcases Nat.lt_or_ge cIdx 2 with hlt2 | hge2
      · have h0 : cIdx = 0 ∨ cIdx = 1 := by omega
        rcases h0 with h | h
        · exact h
        · exfalso
          subst h
          rw [show overProg.decls = [idDecl, chainDecl] from rfl] at hD1
          simp at hD1
          have hlen2 : d.params.length = 2 := by rw [← hD1]; rfl
          rw [hlen2] at hlen1
          omega
      · exfalso
        rw [show overProg.decls = [idDecl, chainDecl] from rfl] at hD1
        rw [List.getElem?_eq_none (by simp; omega)] at hD1
        cases hD1
    rw [hfn] at hD1
    rw [show overProg.decls[0]? = some idDecl from rfl] at hD1
    have hd' : d = idDecl := (Option.some.inj hD1).symm
    have hinc : hInc = overHeap := (Option.some.inj hi).symm
    rw [hinc] at hd
    have hdec : hDec = overMid := by
      rw [closure_sat_steps.2.1] at hd; exact (Option.some.inj hd).symm
    have hB2 : bindParamList idDecl.params [Val.imm 8] [] = some calleeEnv := by
      rw [hd'] at hB; exact hB
    have hB' : bindParamList idDecl.params [Val.imm 8] [] = some [(0, Val.imm 8)] := by decide
    rw [hB'] at hB2
    cases hB2
    have hE' : OmniEval overProg [(0, Val.imm 8)] [] overMid idBody
        (fun v h => v = .imm 9 ∧ h = chainAfter) := by
      rw [hd'] at hE
      rw [hdec] at hE
      simpa [idDecl] using hE
    have h1 := omniEval_letLit_inv hE'
    have h2 := omniEval_letLit_inv h1
    cases h2 with
    | @alloc env' jps' hh' hh'' dst tag objs scalars objVals scPairs vv kk Q' hO hS hA hk =>
      have hObj : objVals = [Val.imm 8] := (Option.some.inj hO).symm
      have hSc : scPairs = closureScalars 1 2 := (Option.some.inj hS).symm
      rw [hObj, hSc] at hA
      rw [sat_alloc] at hA
      cases hA
      cases hk with
      | ret hl' _ hq =>
        have hlp : (((VarEnv.bind [(0, Val.imm 8)] 2 (evalLit (.word .i64 1#64))).bind 3
            (evalLit (.word .i64 2#64))).bind 1 (Val.ptr 1)).lookup? 1 = some (Val.ptr 1) := by decide
        rw [hlp] at hl'
        cases hl'
        exact absurd hq.1 (by decide)
  | @under fuel clVal supplied h Q a o fnIdx arity hInc hDec v h' hsz hne1 hwf1 hcl1 hl1 ho1 hlt1 hi hd hv hq =>
    have ha0 : a = 0 := by cases hcl1; rfl
    rw [ha0] at hl1
    rw [show overHeap.lookup? 0 = some
        { rc := 1, tag := closureTag, objs := [], scalars := closureScalars 0 1 } from rfl] at hl1
    cases hl1
    have har1 : arity = 1 := by
      have h1 : closureScalars 0 1 = closureScalars fnIdx arity := ho1.2.1
      simp only [closureScalars, List.cons.injEq, and_true, Prod.mk.injEq, true_and] at h1
      have h2 : (1#64 : BitVec 64) = BitVec.ofNat 64 arity := h1.2
      have hlt64 : arity < 2 ^ 64 := ho1.2.2.2.2.2
      have hnat := congrArg BitVec.toNat h2
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hnat
      omega
    rw [har1] at hlt1
    exact absurd hlt1 (by decide)
  | @over fuel clVal supplied h Q Qmid a o fnIdx arity hsz hne1 hwf1 hcl1 hl1 ho1 hgt1 hmid hrest =>
    have ha0 : a = 0 := by cases hcl1; rfl
    rw [ha0] at hl1
    rw [show overHeap.lookup? 0 = some
        { rc := 1, tag := closureTag, objs := [], scalars := closureScalars 0 1 } from rfl] at hl1
    cases hl1
    have har1 : arity = 1 := by
      have h1 : closureScalars 0 1 = closureScalars fnIdx arity := ho1.2.1
      simp only [closureScalars, List.cons.injEq, and_true, Prod.mk.injEq, true_and] at h1
      have h2 : (1#64 : BitVec 64) = BitVec.ofNat 64 arity := h1.2
      have hlt64 : arity < 2 ^ 64 := ho1.2.2.2.2.2
      have hnat := congrArg BitVec.toNat h2
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hnat
      omega
    rw [har1] at hgt1
    exact absurd hgt1 (by decide)

end LeanNative.Proofs.Lowering.ClosureApply
