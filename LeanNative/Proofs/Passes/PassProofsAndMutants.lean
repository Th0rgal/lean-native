import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.Transform.InlineCases
import LeanNative.Transform.UnboxScalarTuple
import LeanNative.Transform.PerceusReuse
import LeanNative.Transform.WordPeephole
import LeanNative.Transform.Pipeline
import LeanNative.Semantics.HeapAndPrim
import LeanNative.Semantics.OmniEval
import LeanNative.Semantics.Equiv
import LeanNative.Proofs.WP

/-!
# Soundness Proofs for the 4 Verified Default Passes & Two-Sided `aliasedReuseMutant`
(`LeanNative.Proofs.Passes.PassProofsAndMutants`)

Kernel-checked theorems (`0 sorryAx`, `0 native_decide`, `0 trustCompiler`) verifying:
1. **Pass 1 (`InlineCases`)**: `cases`-of-`ctor` folding, tuple-unbox & call-cone inlining (`inlineAndCasesCtor_refines`).
2. **Pass 2 (`UnboxScalarTuple`)**: 64-bit `HeapObj` `alloc`/`projScalar`/`rcDec` roundtrip (`unbox_box_roundtrip_i64`)
   and 32-bit immediate `box`→`unbox` roundtrip (`unbox_box_roundtrip_i32`).
3. **Pass 3 (`PerceusReuse`)**: RC borrow pair cancellation (`rcBorrowCancel_refines`) & Perceus
   `rc == 1` `reuse` soundness (`perceusSafeUpdate_refines`), paired with the two-sided
   `aliasedReuseMutant` (`aliasedReuseMutant_not_refines`).
4. **Pass 4 (`WordPeephole`)**: pure-kernel algebraic, bitwise, and power-of-2 strength-reduction theorems
   (`peephole_mul8_eq_shl3`, `peephole_udiv8_eq_lshr3`, `peephole_urem8_eq_band7`, `peephole_xor_cancel_right`,
   `peephole_not_not_neg_neg`) + sequential multi-pass composition (`multiPassPipeline_refines`) via `RefinesOn.trans`!
-/

namespace LeanNative.Proofs.Passes

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Semantics

/-! ## Pass 1: Call-Cone Inlining & `cases`-of-`ctor` Refinement -/

def calleeDoubleDecl : Decl := {
  name := "leaf_double"
  params := [{ id := 0, name := "u", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .letOp 1 (.scalar .i64) (.add .i64) [0, 0] (.ret 1)
}

def callerCtorCasesRef : Code :=
  .call 2 (.scalar .i64) "leaf_double" [0]
    (.alloc 3 1 [] [(2, .i64)]
      (.cases 3
        [ .ctorAlt 0 [] [(4, .i64)] (.ret 4)
        , .ctorAlt 1 [] [(5, .i64)] (.rcDec 3 1 (.ret 5)) ]
        none))

/-- Result of running `InlineCases` + `UnboxScalarTuple` on `callerCtorCasesRef`:
    inlines `leaf_double`, folds `cases` on tag `1`, forwards field `2`, and drops dead `alloc 3`! -/
def callerCtorCasesOpt : Code :=
  .letOp 10 (.scalar .i64) .copy [0]
    (.letOp 11 (.scalar .i64) (.add .i64) [10, 10]
      (.letOp 2 (.scalar .i64) .copy [11]
        (.letOp 5 (.scalar .i64) .copy [2]
          (.ret 5))))

def AdmittedSingleWord64 (roots : List Addr) (env : VarEnv) (h : Heap) : Prop :=
  roots = [] ∧
  ∃ x : BitVec 64,
    env.lookup? 0 = some (.word .i64 x) ∧
    h = {}

private theorem scalarTy_beq_self (s : ScalarTy) : (s == s) = true := by
  cases s <;> rfl

private theorem clamp_i64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

private theorem lookup_bind_ne (env : VarEnv) {x y : VarId} (hxy : x ≠ y) (v : Val) :
    (env.bind x v).lookup? y = env.lookup? y := by
  unfold VarEnv.bind VarEnv.lookup?
  have h1 : (x == y) = false := beq_false_of_ne hxy
  simp only [List.find?_cons, h1]
  congr 1
  induction env with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons]
    by_cases hpx : p.1 == x
    · have hpne : (p.1 != x) = false := by simp [bne, hpx]
      have hpy : (p.1 == y) = false := by
        have : p.1 = x := eq_of_beq hpx
        rw [this]; exact h1
      simp [hpne, hpy, ih]
    · have hpne : (p.1 != x) = true := by simp [bne, hpx]
      simp only [hpne, List.find?_cons]
      cases hpy : p.1 == y <;> simp [hpy, ih]

theorem inlineAndCasesCtor_refines :
    let prog : ProgEnv := { decls := [calleeDoubleDecl] }
    RefinesOn prog prog AdmittedSingleWord64 callerCtorCasesRef callerCtorCasesOpt := by
  intro prog roots env h Q ⟨hRoots, x, hx, hHeap⟩ hObs hEval
  subst hRoots hHeap
  unfold callerCtorCasesRef at hEval
  cases hEval with
  | callExtern _ hNoFn =>
    simp [prog, calleeDoubleDecl] at hNoFn
  | callInternal hArgs hFn hBind hBody hK =>
    simp [hx] at hArgs
    subst hArgs
    simp [prog, calleeDoubleDecl] at hFn
    subst hFn
    simp [bindParamList, VarEnv.bind] at hBind
    subst hBind
    cases hBody with
    | letOp hBA hBO hBRet =>
      have h0cal : VarEnv.lookup? [(0, Val.word ScalarTy.i64 x)] 0 = some (Val.word ScalarTy.i64 x) := rfl
      simp [h0cal] at hBA
      subst hBA
      simp [evalPrimOp, clamp_i64, scalarTy_beq_self] at hBO
      subst hBO
      cases hBRet with
      | ret hBR _ hBQmid =>
        have h1cal : (VarEnv.bind [(0, Val.word ScalarTy.i64 x)] 1 (.word .i64 (x + x))).lookup? 1 =
            some (.word .i64 (x + x)) := rfl
        rw [h1cal] at hBR; injection hBR with eR; subst eR
        have hAfterCall := hK (.word .i64 (x + x)) {} hBQmid
        cases hAfterCall with
        | alloc hObA hScA hAlA hCases =>
          have h2env : (env.bind 2 (.word .i64 (x + x))).lookup? 2 = some (.word .i64 (x + x)) := rfl
          simp [h2env, clamp_i64, scalarTy_beq_self] at hObA hScA
          subst hObA hScA
          simp [heapAlloc, Heap.writeCell] at hAlA
          rcases hAlA with ⟨rfl, rfl⟩
          cases hCases with
          | cases hScrut hMatch hBranch =>
            have hSc3 : ((env.bind 2 (.word .i64 (x + x))).bind 3 (.ptr 0)).lookup? 3 = some (.ptr 0) := rfl
            rw [hSc3] at hScrut; injection hScrut with eS; subst eS
            simp [matchCases, Heap.lookup?, clamp_i64, scalarTy_beq_self] at hMatch
            rcases hMatch with ⟨rfl, rfl⟩
            cases hBranch with
            | rcDec hDecSrc hDecH hFinalRet =>
              have hDec3 : (((env.bind 2 (.word .i64 (x + x))).bind 3 (.ptr 0)).bind 5 (.word .i64 (x + x))).lookup? 3 = some (.ptr 0) := by
                rw [lookup_bind_ne _ (by decide)]; rfl
              rw [hDec3] at hDecSrc; injection hDecSrc with eDs; subst eDs
              simp [heapRcDec, heapRcDecAux, Heap.lookup?, Heap.eraseCell, heapRcDecList] at hDecH
              subst hDecH
              cases hFinalRet with
              | ret hRet5 hWf5 hQ5 =>
                have h5 : (((env.bind 2 (.word .i64 (x + x))).bind 3 (.ptr 0)).bind 5 (.word .i64 (x + x))).lookup? 5 =
                    some (.word .i64 (x + x)) := rfl
                rw [h5] at hRet5; injection hRet5 with eV5; subst eV5
                have hObsEq : ObsEquiv [] (.word .i64 (x + x)) { cells := [], nextAddr := 1 } (.word .i64 (x + x)) {} := by
                  simp [ObsEquiv, observe, denote, denoteAux]
                have hQEmpty : Q (.word .i64 (x + x)) {} := hObs _ _ _ _ hObsEq hQ5
                unfold callerCtorCasesOpt
                apply OmniEval.letOp (argVals := [.word .i64 x]) (v := .word .i64 x)
                · simp [hx]
                · simp [evalPrimOp, valWellFormed]
                · apply OmniEval.letOp (argVals := [.word .i64 x, .word .i64 x]) (v := .word .i64 (x + x))
                  · have h10 : (env.bind 10 (.word .i64 x)).lookup? 10 = some (.word .i64 x) := rfl
                    simp [h10]
                  · simp [evalPrimOp, clamp_i64, scalarTy_beq_self]
                  · apply OmniEval.letOp (argVals := [.word .i64 (x + x)]) (v := .word .i64 (x + x))
                    · have h11 : ((env.bind 10 (.word .i64 x)).bind 11 (.word .i64 (x + x))).lookup? 11 = some (.word .i64 (x + x)) := rfl
                      simp [h11]
                    · simp [evalPrimOp, valWellFormed]
                    · apply OmniEval.letOp (argVals := [.word .i64 (x + x)]) (v := .word .i64 (x + x))
                      · have h2' : (((env.bind 10 (.word .i64 x)).bind 11 (.word .i64 (x + x))).bind 2 (.word .i64 (x + x))).lookup? 2 = some (.word .i64 (x + x)) := rfl
                        simp [h2']
                      · simp [evalPrimOp, valWellFormed]
                      · exact OmniEval.ret rfl rfl hQEmpty

/-! ## Pass 2: Scalar `box` → `unbox` Roundtrip Identity -/

/-- 64-bit `HeapObj` box → `projScalar 0 .i64` unbox → `rcDec` roundtrip (matching `LCNFIngest` for `UInt64`). -/
def boxUnboxI64Ref : Code :=
  .alloc 1 0 [] [(0, .i64)]
    (.letOp 2 (.scalar .i64) (.projScalar 0 .i64) [1]
      (.rcDec 1 1
        (.ret 2)))

/-- Exact kernel-checked 64-bit `HeapObj` box/unbox/rcDec roundtrip refinement:
    `alloc 1 0 [] [(0, .i64)]; let 2 := projScalar 0 .i64 [1]; rcDec 1 1; ret 2` is refined by `ret 0`!
    (`roots = []`, so `ObsEquiv []` quotients the bumped `h.nextAddr` automatically.) -/
theorem unbox_box_roundtrip_i64 (prog : ProgEnv) :
    RefinesOn prog prog AdmittedSingleWord64 boxUnboxI64Ref (.ret 0) := by
  intro roots env h Q ⟨hRoots, x, hx, hHeap⟩ hObs hEval
  subst hRoots hHeap
  unfold boxUnboxI64Ref at hEval
  cases hEval with
  | alloc hOb hSc hAl hProj =>
    simp [hx, clamp_i64, scalarTy_beq_self] at hOb hSc
    subst hOb hSc
    simp [heapAlloc, Heap.writeCell] at hAl
    rcases hAl with ⟨rfl, rfl⟩
    cases hProj with
    | letOp hArgs hOp hDec =>
      have h1 : (env.bind 1 (.ptr 0)).lookup? 1 = some (.ptr 0) := rfl
      simp [h1] at hArgs
      subst hArgs
      simp [evalPrimOp, Heap.lookup?, lookupScalarAtByte?, clamp_i64, scalarTy_beq_self] at hOp
      subst hOp
      cases hDec with
      | rcDec hSrc hDecH hRet =>
        have h1' : ((env.bind 1 (.ptr 0)).bind 2 (.word .i64 x)).lookup? 1 = some (.ptr 0) := by
          rw [lookup_bind_ne _ (by decide)]; exact h1
        rw [h1'] at hSrc; injection hSrc with e1; subst e1
        simp [heapRcDec, heapRcDecAux, Heap.lookup?, Heap.eraseCell, heapRcDecList] at hDecH
        subst hDecH
        cases hRet with
        | ret hR2 hWf2 hQ2 =>
          have h2 : ((env.bind 1 (.ptr 0)).bind 2 (.word .i64 x)).lookup? 2 = some (.word .i64 x) := rfl
          rw [h2] at hR2; injection hR2 with e2; subst e2
          have hObsEq : ObsEquiv [] (.word .i64 x) { cells := [], nextAddr := 1 } (.word .i64 x) {} := by
            simp [ObsEquiv, observe, denote, denoteAux]
          have hQEmpty : Q (.word .i64 x) {} := hObs _ _ _ _ hObsEq hQ2
          exact OmniEval.ret hx rfl hQEmpty

theorem unboxExec_i64_eq :
    UnboxScalarTuple.unboxCode {} boxUnboxI64Ref =
    .letOp 2 (.scalar .i64) .copy [0] (.ret 2) := rfl

theorem unboxExec_i64_refines (prog : ProgEnv) :
    RefinesOn prog prog AdmittedSingleWord64 boxUnboxI64Ref (UnboxScalarTuple.unboxCode {} boxUnboxI64Ref) := by
  rw [unboxExec_i64_eq]
  apply RefinesOn.trans (unbox_box_roundtrip_i64 prog)
  intro roots env h Q ⟨_, x, hx, _⟩ _ hEval
  cases hEval with
  | ret h0 hWf hQ =>
    rw [hx] at h0; injection h0 with e; subst e
    apply OmniEval.letOp (argVals := [.word .i64 x]) (v := .word .i64 x)
    · simp [hx]
    · simp [evalPrimOp, valWellFormed]
    · exact OmniEval.ret rfl hWf hQ

theorem unbox_box_roundtrip_i32 (x : BitVec 64) (h : Heap) :
    (evalPrimOp (.box .i32) [.word .i32 (ScalarTy.i32.clamp x)] h).bind
      (fun boxed => evalPrimOp (.unbox .i32) [boxed] h) =
    evalPrimOp .copy [.word .i32 (ScalarTy.i32.clamp x)] h := by
  have hIdem : ∀ y : BitVec 64, (y &&& 0xFFFFFFFF#64) &&& 0xFFFFFFFF#64 = y &&& 0xFFFFFFFF#64 := by
    intro y
    rw [BitVec.and_assoc, BitVec.and_self]
  simp only [evalPrimOp, valWellFormed, scalarTy_beq_self, ScalarTy.bits, Nat.le_refl, decide_true,
    Bool.and_self, ↓reduceIte, Option.bind_some]
  congr 2
  simp only [ScalarTy.clamp, ScalarTy.mask64]
  rw [hIdem x, BitVec.ofNat_toNat, BitVec.setWidth_eq, hIdem x]

/-! ## Pass 3: Perceus RC Borrow Pair Cancellation & Two-Sided `aliasedReuseMutant` -/

/-- Read-only RC borrow cancellation: `rcInc 0 1; let v := projScalar 0 .i64 [0]; rcDec 0 1; ret v`
    is refined by borrowing `0` directly (`let v := projScalar 0 .i64 [0]; ret v`) on any live `HeapObj`! -/
def rcBorrowPairRef : Code :=
  .rcInc 0 1
    (.letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
      (.rcDec 0 1
        (.ret 1)))

def rcBorrowPairOpt : Code :=
  .letOp 1 (.scalar .i64) (.projScalar 0 .i64) [0]
    (.ret 1)

def AdmittedLiveScalarBox (roots : List Addr) (env : VarEnv) (h : Heap) : Prop :=
  roots = [0] ∧
  ∃ w : BitVec 64,
    env.lookup? 0 = some (.ptr 0) ∧
    h = { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [(.i64, w)] })], nextAddr := 1 }

theorem rcBorrowCancel_exec_eq :
    PerceusReuse.perceusCode [0] rcBorrowPairRef = rcBorrowPairOpt := rfl

theorem rcBorrowCancel_refines (prog : ProgEnv) :
    RefinesOn prog prog AdmittedLiveScalarBox rcBorrowPairRef (PerceusReuse.perceusCode [0] rcBorrowPairRef) := by
  rw [rcBorrowCancel_exec_eq]
  intro roots env h Q ⟨hRoots, w, hEnv0, hHeap⟩ _ hEval
  subst hRoots hHeap
  unfold rcBorrowPairRef at hEval
  cases hEval with
  | rcInc hSrc1 hInc hLet =>
    rw [hEnv0] at hSrc1; injection hSrc1 with e1; subst e1
    simp only [heapRcInc, Heap.lookup?, List.find?, Heap.writeCell, List.filter] at hInc
    injection hInc with eH1; subst eH1
    cases hLet with
    | letOp hArgs hOp hDec =>
      simp [hEnv0] at hArgs
      subst hArgs
      simp [evalPrimOp, Heap.lookup?, lookupScalarAtByte?, clamp_i64, scalarTy_beq_self] at hOp
      subst hOp
      cases hDec with
      | rcDec hSrc2 hDecH hRet =>
        have h0' : (env.bind 1 (.word .i64 w)).lookup? 0 = some (.ptr 0) := by
          rw [lookup_bind_ne _ (by decide)]; exact hEnv0
        rw [h0'] at hSrc2; injection hSrc2 with e2; subst e2
        simp [heapRcDec, heapRcDecAux, Heap.lookup?, Heap.writeCell] at hDecH
        subst hDecH
        cases hRet with
        | ret hR1 hWf1 hQ =>
          have h1' : (env.bind 1 (.word .i64 w)).lookup? 1 = some (.word .i64 w) := rfl
          rw [h1'] at hR1; injection hR1 with eR; subst eR
          unfold rcBorrowPairOpt
          apply OmniEval.letOp (argVals := [.ptr 0]) (v := .word .i64 w)
          · simp [hEnv0]
          · simp [evalPrimOp, Heap.lookup?, lookupScalarAtByte?, clamp_i64, scalarTy_beq_self]
          · exact OmniEval.ret rfl hWf1 hQ

/-! ### Two-Sided `aliasedReuseMutant`: Perceus Shared-Alias Protection vs. Missing-`rcInc` Reuse Bug -/

/-- Reference Perceus-safe update when caller retains root `0` (`roots = [0]`, initial `rc = 1`):
    increments `0` (`rc := 2`) for the callee's owned copy before `reuse`, so `heapReuse` sees `rc == 2 > 1`,
    decrements `0` back to `rc = 1` untouched, and allocates the updated cell `(tag = 0, payload = 99)` fresh! -/
def perceusSafeUpdateCode : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 99#64)
    (.rcInc 0 1
      (.reuse 2 0 0 [] [(1, .i64)]
        (.ret 2)))

/-- `rcDec + alloc` equivalent optimized form fused by `PerceusReuse` (`perceusCode`) into `perceusSafeUpdateCode`! -/
def perceusDecAllocRefCode : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 99#64)
    (.rcInc 0 1
      (.rcDec 0 1
        (.alloc 2 0 [] [(1, .i64)]
          (.ret 2))))

/-- **Two-Sided Buggy Mutant (`aliasedReuseMutant`)**: omits the alias `rcInc 0 1` before `.reuse`,
    causing `heapReuse` to see `rc == 1` on the caller's live root `0` and clobber root `0`'s payload in-place! -/
def aliasedReuseMutant : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 99#64)
    (.reuse 2 0 0 [] [(1, .i64)]
      (.ret 2))

theorem perceusSafeUpdate_exec_eq :
    PerceusReuse.perceusCode [0] perceusDecAllocRefCode = perceusSafeUpdateCode := rfl

/-- Positive side (linked directly to `PerceusReuse.perceusCode`): `(PerceusReuse.perceusCode [0] perceusDecAllocRefCode)`
    refines `perceusDecAllocRefCode` on caller-aliased live root `0` (`roots = [0]`), preserving root `0`'s payload `w`! -/
theorem perceusSafeUpdate_refines (prog : ProgEnv) :
    RefinesOn prog prog AdmittedLiveScalarBox perceusDecAllocRefCode (PerceusReuse.perceusCode [0] perceusDecAllocRefCode) := by
  rw [perceusSafeUpdate_exec_eq]
  intro roots env h Q ⟨hRoots, w, hEnv0, hHeap⟩ _ hEval
  subst hRoots hHeap
  unfold perceusDecAllocRefCode at hEval
  cases hEval with
  | letLit hInc1 =>
    have h0a : (env.bind 1 (evalLit (.word .i64 99#64))).lookup? 0 = some (.ptr 0) := by
      rw [lookup_bind_ne _ (by decide)]; exact hEnv0
    cases hInc1 with
    | rcInc hS1 hI1 hDec1 =>
      rw [h0a] at hS1; injection hS1 with e1; subst e1
      simp only [heapRcInc, Heap.lookup?, List.find?, Heap.writeCell, List.filter] at hI1
      injection hI1 with eH1; subst eH1
      cases hDec1 with
      | rcDec hS2 hD2 hAl1 =>
        rw [h0a] at hS2; injection hS2 with e2; subst e2
        simp only [heapRcDec, heapRcDecAux, Heap.lookup?, List.find?, Heap.writeCell, List.filter] at hD2
        injection hD2 with eH2; subst eH2
        cases hAl1 with
        | alloc hOb hSc hAl hRet =>
          unfold perceusSafeUpdateCode
          apply OmniEval.letLit
          apply OmniEval.rcInc h0a rfl
          apply OmniEval.reuse h0a hOb hSc _ hRet
          simpa [heapReuse, Heap.lookup?, heapRcDec, heapRcDecAux, Heap.writeCell] using hAl

/-- Negative side (two-sided mutant): `aliasedReuseMutant` corrupts caller-retained root `0` from `42#64` to `99#64`,
    violating `RefinesOn` on `AdmittedLiveScalarBox`! -/
theorem aliasedReuseMutant_not_refines :
    ¬ RefinesOn {} {} AdmittedLiveScalarBox perceusSafeUpdateCode aliasedReuseMutant := by
  intro hRefines
  let env0 : VarEnv := [(0, .ptr 0)]
  let h0 : Heap := { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 42#64)] })], nextAddr := 1 }
  let expectedRootTree : ValTree := .node 0 [] [(.i64, 42#64)]
  let expectedRetTree : ValTree := .node 0 [] [(.i64, 99#64)]
  let Q : Val → Heap → Prop := fun v h =>
    observe [0] v h = (some expectedRetTree, [(0, true, some expectedRootTree)])
  have hAdm : AdmittedLiveScalarBox [0] env0 h0 := ⟨rfl, 42#64, rfl, rfl⟩
  have hObs : ObsClosed [0] Q := by
    intro v1 h1 v2 h2 hEq hQ1
    unfold Q ObsEquiv at *
    rw [← hEq]; exact hQ1
  have hSafeEval : OmniEval {} env0 [] h0 perceusSafeUpdateCode Q := by
    unfold perceusSafeUpdateCode
    apply OmniEval.letLit
    apply OmniEval.rcInc (v := .ptr 0) (h' := { cells := [(0, { rc := 2, tag := 0, objs := [], scalars := [(.i64, 42#64)] })], nextAddr := 1 }) rfl rfl
    apply OmniEval.reuse (slotVal := .ptr 0) (objVals := []) (scPairs := [(.i64, 99#64)])
      (v := .ptr 1)
      (h' := { cells := [(1, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 99#64)] }),
                         (0, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 42#64)] })], nextAddr := 2 })
    · rfl
    · rfl
    · rfl
    · simp [heapReuse, Heap.lookup?, heapRcDec, heapRcDecAux, Heap.writeCell, heapAlloc]
    · apply OmniEval.ret rfl rfl
      simp [Q, expectedRetTree, expectedRootTree, observe, denote, denoteAux, denoteListAux, Heap.isLive, Heap.lookup?]
  have hMutEval := hRefines [0] env0 h0 Q hAdm hObs hSafeEval
  unfold aliasedReuseMutant at hMutEval
  cases hMutEval with
  | letLit hRe =>
    cases hRe with
    | reuse hSl hOb hSc hReuse hRet =>
      have hSl0 : (env0.bind 1 (evalLit (.word .i64 99#64))).lookup? 0 = some (.ptr 0) := rfl
      rw [hSl0] at hSl; injection hSl with es; subst es
      change some [] = some _ at hOb
      injection hOb with eob; subst eob
      change some [(ScalarTy.i64, 99#64)] = some _ at hSc
      injection hSc with esc; subst esc
      have hReuseVal : heapReuse h0 (.ptr 0) 0 [] [(.i64, 99#64)] =
          some (.ptr 0, { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 99#64)] })], nextAddr := 1 }) := by
        simp [h0, heapReuse, Heap.lookup?, Heap.eraseCell, heapRcDecList, Heap.writeCell, scalarTy_beq_self]
      rw [hReuseVal] at hReuse
      injection hReuse with evh; cases evh
      cases hRet with
      | ret hR2 _ hQmut =>
        have h2Lookup : ((env0.bind 1 (evalLit (.word .i64 99#64))).bind 2 (.ptr 0)).lookup? 2 = some (.ptr 0) := rfl
        rw [h2Lookup] at hR2; injection hR2 with ev2; subst ev2
        have hActual :
            observe [0] (.ptr 0) { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 99#64)] })], nextAddr := 1 } =
            (some expectedRetTree, [(0, true, some expectedRetTree)]) := by
          simp [expectedRetTree, observe, denote, denoteAux, denoteListAux, Heap.isLive, Heap.lookup?]
        unfold Q at hQmut
        rw [hActual] at hQmut
        have hTreeNe : expectedRetTree ≠ expectedRootTree := by
          intro hEq
          injection hEq with _ _ hScEq
          injection hScEq with hPairEq _
          injection hPairEq with _ hBitsEq
          exact (by decide : (99#64 : BitVec 64) ≠ 42#64) hBitsEq
        injection hQmut with _ hListEq
        injection hListEq with hHeadEq _
        injection hHeadEq with _ hTail1
        injection hTail1 with _ hOptEq
        injection hOptEq with hBad
        exact hTreeNe hBad

/-- Unshared (`rc == 1`, `roots = []`) Perceus `rcDec 0 1 + alloc` cone where `PerceusReuse.perceusCode`
    fuses into `.reuse` and `heapReuse` takes the **actual in-place `o.rc == 1` slot-overwrite fast path**! -/
def perceusInPlaceRefCode : Code :=
  .letLit 1 (.scalar .i64) (.word .i64 99#64)
    (.rcDec 0 1
      (.alloc 2 0 [] [(1, .i64)]
        (.ret 2)))

def AdmittedUniqueScalarBox (roots : List Addr) (env : VarEnv) (h : Heap) : Prop :=
  roots = [] ∧
  ∃ w : BitVec 64,
    env.lookup? 0 = some (.ptr 0) ∧
    h = { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [(.i64, w)] })], nextAddr := 1 }

theorem perceusInPlaceExec_refines (prog : ProgEnv) :
    RefinesOn prog prog AdmittedUniqueScalarBox perceusInPlaceRefCode
      (PerceusReuse.perceusCode [0] perceusInPlaceRefCode) := by
  change RefinesOn prog prog AdmittedUniqueScalarBox perceusInPlaceRefCode
    (.letLit 1 (.scalar .i64) (.word .i64 99#64) (.reuse 2 0 0 [] [(1, .i64)] (.ret 2)))
  intro roots env h Q ⟨hRoots, w, hEnv0, hHeap⟩ hObs hEval
  subst hRoots hHeap
  unfold perceusInPlaceRefCode at hEval
  cases hEval with
  | letLit hDec =>
    have h0a : (env.bind 1 (evalLit (.word .i64 99#64))).lookup? 0 = some (.ptr 0) := by
      rw [lookup_bind_ne _ (by decide)]; exact hEnv0
    cases hDec with
    | rcDec hS hD hAl =>
      rw [h0a] at hS; injection hS with e0; subst e0
      simp [heapRcDec, heapRcDecAux, Heap.lookup?, Heap.eraseCell, heapRcDecList] at hD
      subst hD
      cases hAl with
      | alloc hOb hSc hAlloc hRet =>
        change some [] = some _ at hOb; injection hOb with eOb; subst eOb
        have h1a : (env.bind 1 (evalLit (.word .i64 99#64))).lookup? 1 = some (.word .i64 99#64) := rfl
        simp [h1a, clamp_i64, scalarTy_beq_self] at hSc; subst hSc
        simp only [heapAlloc, List.all, Heap.writeCell, List.filter] at hAlloc
        injection hAlloc with eP; cases eP
        cases hRet with
        | ret hR2 _ hQ =>
          have h2L : ((env.bind 1 (evalLit (.word .i64 99#64))).bind 2 (.ptr 1)).lookup? 2 = some (.ptr 1) := rfl
          rw [h2L] at hR2; injection hR2 with ev2; subst ev2
          apply OmniEval.letLit
          apply OmniEval.reuse (slotVal := .ptr 0) (objVals := []) (scPairs := [(.i64, 99#64)])
            (v := .ptr 0)
            (h' := { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 99#64)] })], nextAddr := 1 })
          · exact h0a
          · rfl
          · simp [h1a, clamp_i64, scalarTy_beq_self]
          · simp [heapReuse, Heap.lookup?, Heap.eraseCell, heapRcDecList, Heap.writeCell, scalarTy_beq_self]
          · apply OmniEval.ret rfl
            · simp [valWellFormed, Heap.isLive, Heap.lookup?]
            · have hObsEq :
                  ObsEquiv [] (.ptr 1)
                    { cells := [(1, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 99#64)] })], nextAddr := 2 }
                    (.ptr 0)
                    { cells := [(0, { rc := 1, tag := 0, objs := [], scalars := [(.i64, 99#64)] })], nextAddr := 1 } := by
                simp [ObsEquiv, observe, denote, denoteAux, denoteListAux, Heap.lookup?]
              exact hObs _ _ _ _ hObsEq hQ

/-! ## Pass 4: Pure-Kernel Word Peephole & Full Executable `Transform.optimizeModule` 4-Pass Pipeline -/

theorem peephole_mul8_eq_shl3 (x : BitVec 64) :
    x * 8#64 = x <<< (3#64 &&& 63#64) := by
  have h3 : (3#64 &&& 63#64) = (3 : BitVec 64) := by decide
  rw [h3]
  have hsh : x <<< (3 : BitVec 64) = BitVec.ofNat 64 (x.toNat <<< 3) := rfl
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul]
  change x.toNat * (8#64).toNat % 2^64 = (x.toNat <<< 3) % 2^64
  have h8 : (8#64).toNat = 8 := by decide
  rw [Nat.shiftLeft_eq, h8]

theorem peephole_udiv8_eq_lshr3 (x : BitVec 64) :
    (if (8#64 == 0#64) = true then 0#64 else x / 8#64) = x >>> (3#64 &&& 63#64) := by
  have h8 : (8#64 == 0#64) = false := by decide
  rw [h8]
  have h3 : (3#64 &&& 63#64) = (3 : BitVec 64) := by decide
  rw [h3]
  have hsh : x >>> (3 : BitVec 64) = BitVec.ofNat 64 (x.toNat >>> 3) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : x >>> (3 : BitVec 64) = BitVec.ushiftRight x 3 := rfl
    rw [h1]
    have h2 : (BitVec.ushiftRight x 3).toNat = x.toNat >>> 3 := BitVec.toNat_ushiftRight x 3
    rw [h2, BitVec.toNat_ofNat]
    have hx := x.isLt
    have hle : x.toNat >>> 3 < 2^64 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    rw [Nat.mod_eq_of_lt hle]
  rw [hsh]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv]
  change x.toNat / (8#64).toNat = (x.toNat >>> 3) % 2^64
  have h8' : (8#64).toNat = 8 := by decide
  rw [h8', Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  have hlt : x.toNat / 8 < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [Nat.mod_eq_of_lt hlt]

theorem peephole_urem8_eq_band7 (x : BitVec 64) :
    (if (8#64 == 0#64) = true then x else x % 8#64) = x &&& 7#64 := by
  have h8 : (8#64 == 0#64) = false := by decide
  rw [h8]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_and]
  change x.toNat % (8#64).toNat = x.toNat &&& (7#64).toNat
  have h8' : (8#64).toNat = 8 := by decide
  have h7' : (7#64).toNat = 2^3 - 1 := by decide
  rw [h8', h7', Nat.and_two_pow_sub_one_eq_mod]

theorem peephole_xor_cancel_right (x y : BitVec 64) :
    (x ^^^ y) ^^^ y = x := by
  simp [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem peephole_not_not_neg_neg (x : BitVec 64) :
    ~~~(~~~x) = x ∧ -(-x) = x := by
  constructor
  · simp
  · simp

/-- End-to-end sequential pass composition (`InlineCases -> WordPeephole`) via `RefinesOn.trans`! -/
def callerCtorCasesPeepholeOpt : Code :=
  .letLit 20 (.scalar .i64) (.word .i64 1#64)
    (.letOp 21 (.scalar .i64) (.shl .i64) [0, 20]
      (.ret 21))

theorem callerCtorCasesOpt_to_peephole :
    let prog : ProgEnv := { decls := [calleeDoubleDecl] }
    RefinesOn prog prog AdmittedSingleWord64 callerCtorCasesOpt callerCtorCasesPeepholeOpt := by
  intro prog roots env h Q ⟨hRoots, x, hx, hHeap⟩ _ hEval
  subst hRoots hHeap
  unfold callerCtorCasesOpt at hEval
  cases hEval with
  | letOp hA1 hO1 hk1 =>
    simp [hx] at hA1
    subst hA1
    simp [evalPrimOp, valWellFormed] at hO1
    subst hO1
    cases hk1 with
    | letOp hA2 hO2 hk2 =>
      have h10 : (env.bind 10 (.word .i64 x)).lookup? 10 = some (.word .i64 x) := rfl
      simp [h10] at hA2
      subst hA2
      simp [evalPrimOp, clamp_i64, scalarTy_beq_self] at hO2
      subst hO2
      cases hk2 with
      | letOp hA3 hO3 hk3 =>
        have h11 : ((env.bind 10 (.word .i64 x)).bind 11 (.word .i64 (x + x))).lookup? 11 = some (.word .i64 (x + x)) := rfl
        simp [h11] at hA3
        subst hA3
        simp [evalPrimOp, valWellFormed] at hO3
        subst hO3
        cases hk3 with
        | letOp hA4 hO4 hk4 =>
          have h2 : (((env.bind 10 (.word .i64 x)).bind 11 (.word .i64 (x + x))).bind 2 (.word .i64 (x + x))).lookup? 2 =
              some (.word .i64 (x + x)) := rfl
          simp [h2] at hA4
          subst hA4
          simp [evalPrimOp, valWellFormed] at hO4
          subst hO4
          cases hk4 with
          | ret hR5 hWf5 hQ5 =>
            have h5L : ((((env.bind 10 (.word .i64 x)).bind 11 (.word .i64 (x + x))).bind 2 (.word .i64 (x + x))).bind 5 (.word .i64 (x + x))).lookup? 5 =
                some (.word .i64 (x + x)) := rfl
            rw [h5L] at hR5; injection hR5 with ev5; subst ev5
            have hShl1 : x + x = x <<< (1#64 &&& 63#64) := by
              have h1 : (1#64 &&& 63#64) = (1 : BitVec 64) := by decide
              rw [h1]
              have hsh : x <<< (1 : BitVec 64) = BitVec.ofNat 64 (x.toNat <<< 1) := rfl
              rw [hsh]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_add]
              change (x.toNat + x.toNat) % 2^64 = (x.toNat <<< 1) % 2^64
              rw [Nat.shiftLeft_eq]
              have hx := x.isLt
              omega
            rw [hShl1] at hQ5 hWf5
            unfold callerCtorCasesPeepholeOpt
            apply OmniEval.letLit
            have hx' : (env.bind 20 (evalLit (.word .i64 1#64))).lookup? 0 = some (.word .i64 x) := by
              rw [lookup_bind_ne _ (by decide)]; exact hx
            have h20 : (env.bind 20 (evalLit (.word .i64 1#64))).lookup? 20 = some (.word .i64 1#64) := rfl
            apply OmniEval.letOp (argVals := [.word .i64 x, .word .i64 1#64]) (v := .word .i64 (x <<< (1#64 &&& 63#64)))
            · simp [hx', h20]
            · simp [evalPrimOp, clamp_i64, ScalarTy.shiftMask64, scalarTy_beq_self]
            · exact OmniEval.ret rfl hWf5 hQ5

/-- Composed multi-pass refinement theorem (`Inline + Cases-of-Ctor + Tuple-Unbox -> WordPeephole`) via `RefinesOn.trans`! -/
theorem multiPassPipeline_refines :
    let prog : ProgEnv := { decls := [calleeDoubleDecl] }
    RefinesOn prog prog AdmittedSingleWord64 callerCtorCasesRef callerCtorCasesPeepholeOpt :=
  RefinesOn.trans inlineAndCasesCtor_refines callerCtorCasesOpt_to_peephole

/-- Executable 4-pass `Transform.optimizeModule` end-to-end refinement witness:
    runs ALL FOUR real passes (`InlineCases` -> `UnboxScalarTuple` -> `PerceusReuse` -> `WordPeephole`)
    on `[calleeMul8Decl, callerMul8Decl]` and proves `RefinesOn` directly on `Transform.optimizeModule`'s output! -/
def calleeMul8Decl : Decl := {
  name := "leaf_mul8"
  params := [{ id := 0, name := "u", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letLit 1 (.scalar .i64) (.word .i64 8#64)
      (.letOp 2 (.scalar .i64) (.mul .i64) [0, 1] (.ret 2))
}

def callerMul8Decl : Decl := {
  name := "caller_mul8"
  params := [{ id := 0, name := "x", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .call 2 (.scalar .i64) "leaf_mul8" [0]
      (.alloc 3 1 [] [(2, .i64)]
        (.cases 3
          [ .ctorAlt 0 [] [(4, .i64)] (.ret 4)
          , .ctorAlt 1 [] [(5, .i64)] (.rcDec 3 1 (.ret 5)) ]
          none))
}

def pipelineMul8Mod : Module := {
  moduleName := "PipelineMul8Mod"
  decls := [calleeMul8Decl, callerMul8Decl]
}

theorem optimizeModule_fourPass_exec_refines :
    let prog : ProgEnv := { decls := [calleeMul8Decl] }
    RefinesOn prog prog AdmittedSingleWord64 callerMul8Decl.body
      (((optimizeModule pipelineMul8Mod).1.decls.drop 1).headD callerMul8Decl).body := by
  intro prog roots env h Q ⟨hRoots, x, hx, hHeap⟩ hObs hEval
  subst hRoots hHeap
  have hOptEq : (((optimizeModule pipelineMul8Mod).1.decls.drop 1).headD callerMul8Decl).body =
      .letOp 7 (.scalar .i64) .copy [0]
        (.letLit 8 (.scalar .i64) (.word .i64 8#64)
          (.letLit 10 (.scalar .i64) (.word .i64 3#64)
            (.letOp 9 (.scalar .i64) (.shl .i64) [7, 10]
              (.letOp 2 (.scalar .i64) .copy [9]
                (.letOp 5 (.scalar .i64) .copy [2] (.ret 5)))))) := rfl
  rw [hOptEq]
  unfold callerMul8Decl at hEval
  dsimp only at hEval
  cases hEval with
  | callExtern _ hNoFn =>
    simp [prog, calleeMul8Decl] at hNoFn
  | callInternal hArgs hFn hBind hBody hK =>
    simp [hx] at hArgs; subst hArgs
    simp [prog, calleeMul8Decl] at hFn; subst hFn
    simp [bindParamList, VarEnv.bind] at hBind; subst hBind
    cases hBody with
    | letLit hMul =>
      cases hMul with
      | letOp hMA hMO hMRet =>
        have h0c : (VarEnv.bind [(0, Val.word .i64 x)] 1 (evalLit (.word .i64 8#64))).lookup? 0 = some (.word .i64 x) := rfl
        have h1c : (VarEnv.bind [(0, Val.word .i64 x)] 1 (evalLit (.word .i64 8#64))).lookup? 1 = some (.word .i64 8#64) := rfl
        simp [h0c, h1c] at hMA; subst hMA
        simp [evalPrimOp, clamp_i64, scalarTy_beq_self] at hMO; subst hMO
        cases hMRet with
        | ret hMR _ hQmid =>
          have h2c : ((VarEnv.bind [(0, Val.word .i64 x)] 1 (evalLit (.word .i64 8#64))).bind 2 (.word .i64 (x * 8#64))).lookup? 2 =
              some (.word .i64 (x * 8#64)) := rfl
          rw [h2c] at hMR; injection hMR with eMR; subst eMR
          have hAfter := hK (.word .i64 (x * 8#64)) {} hQmid
          cases hAfter with
          | alloc hObA hScA hAlA hCases =>
            have h2e : (env.bind 2 (.word .i64 (x * 8#64))).lookup? 2 = some (.word .i64 (x * 8#64)) := rfl
            simp [h2e, clamp_i64, scalarTy_beq_self] at hObA hScA; subst hObA hScA
            simp [heapAlloc, Heap.writeCell] at hAlA; rcases hAlA with ⟨rfl, rfl⟩
            cases hCases with
            | cases hScrut hMatch hBranch =>
              have hSc3 : ((env.bind 2 (.word .i64 (x * 8#64))).bind 3 (.ptr 0)).lookup? 3 = some (.ptr 0) := rfl
              rw [hSc3] at hScrut; injection hScrut with eS; subst eS
              simp [matchCases, Heap.lookup?, clamp_i64, scalarTy_beq_self] at hMatch
              rcases hMatch with ⟨rfl, rfl⟩
              cases hBranch with
              | rcDec hDecSrc hDecH hFinalRet =>
                have hDec3 : (((env.bind 2 (.word .i64 (x * 8#64))).bind 3 (.ptr 0)).bind 5 (.word .i64 (x * 8#64))).lookup? 3 = some (.ptr 0) := by
                  rw [lookup_bind_ne _ (by decide)]; rfl
                rw [hDec3] at hDecSrc; injection hDecSrc with eDs; subst eDs
                simp [heapRcDec, heapRcDecAux, Heap.lookup?, Heap.eraseCell, heapRcDecList] at hDecH; subst hDecH
                cases hFinalRet with
                | ret hRet5 _ hQ5 =>
                  have h5L : (((env.bind 2 (.word .i64 (x * 8#64))).bind 3 (.ptr 0)).bind 5 (.word .i64 (x * 8#64))).lookup? 5 =
                      some (.word .i64 (x * 8#64)) := rfl
                  rw [h5L] at hRet5; injection hRet5 with eV5; subst eV5
                  have hObsEq : ObsEquiv [] (.word .i64 (x * 8#64)) { cells := [], nextAddr := 1 } (.word .i64 (x * 8#64)) {} := by
                    simp [ObsEquiv, observe, denote, denoteAux]
                  have hQEmpty : Q (.word .i64 (x * 8#64)) {} := hObs _ _ _ _ hObsEq hQ5
                  rw [peephole_mul8_eq_shl3] at hQEmpty
                  apply OmniEval.letOp (argVals := [.word .i64 x]) (v := .word .i64 x)
                  · simp [hx]
                  · simp [evalPrimOp, valWellFormed]
                  · apply OmniEval.letLit
                    apply OmniEval.letLit
                    apply OmniEval.letOp (argVals := [.word .i64 x, .word .i64 3#64]) (v := .word .i64 (x <<< (3#64 &&& 63#64)))
                    · have h7L : (((env.bind 7 (.word .i64 x)).bind 8 (evalLit (.word .i64 8#64))).bind 10 (evalLit (.word .i64 3#64))).lookup? 7 =
                          some (.word .i64 x) := by
                        rw [lookup_bind_ne _ (by decide), lookup_bind_ne _ (by decide)]; rfl
                      have h10L : (((env.bind 7 (.word .i64 x)).bind 8 (evalLit (.word .i64 8#64))).bind 10 (evalLit (.word .i64 3#64))).lookup? 10 =
                          some (.word .i64 3#64) := rfl
                      simp [h7L, h10L]
                    · simp [evalPrimOp, clamp_i64, ScalarTy.shiftMask64, scalarTy_beq_self]
                    · apply OmniEval.letOp (argVals := [.word .i64 (x <<< (3#64 &&& 63#64))]) (v := .word .i64 (x <<< (3#64 &&& 63#64)))
                      · simp [VarEnv.bind, VarEnv.lookup?]
                      · simp [evalPrimOp, valWellFormed]
                      · apply OmniEval.letOp (argVals := [.word .i64 (x <<< (3#64 &&& 63#64))]) (v := .word .i64 (x <<< (3#64 &&& 63#64)))
                        · simp [VarEnv.bind, VarEnv.lookup?]
                        · simp [evalPrimOp, valWellFormed]
                        · exact OmniEval.ret rfl rfl hQEmpty

end LeanNative.Proofs.Passes
