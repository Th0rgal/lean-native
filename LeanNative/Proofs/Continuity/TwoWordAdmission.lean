import LeanNative.Proofs.Lowering.PipeLowerDecl

/-!
# Two-Word Scalar & Boxed Two-Object Ownership Admission (`TwoWordAdmission`)

Establishes both sides of the two-argument `UInt64` entry boundary for functions such as
`rotl64Sip`, `sipRoundV0`, and `sipRoundV1` (and their generated `___boxed` wrappers):

1. **Unboxed scalar admission (`twoWordAdmission` / `twoWordDuplicateRejected`):**
   - For any two `i64` parameters `p, q` with `p.id ≠ q.id` and arbitrary 64-bit words `x, y`,
     discharges `bindParamList`, `pipeOwnAdm`, `ArgsLL`, `ArgsNorm`, and `ObsClosed`.
   - When `p.id = q.id`, `bindParams` rejects the duplicate parameter identifier (`= none`).
2. **Boxed two-object heap admission & RC-aliasing boundary
   (`twoBoxedWordAdmission`, `boxedTwoI64Body_omni_distinct`, `twoBoxedAliasedRc1_rejected`):**
   - Models the exact `LNIR0` body emitted by `LCNFIngest` for `l_rotl64Sip___boxed`,
     `l_sipRoundV0___boxed`, and `l_sipRoundV1___boxed`:
     unbox arg 0 → `rcDec 0 1` → unbox arg 1 → `rcDec 1 1` → call unboxed `i64` kernel →
     `alloc` fresh boxed `UInt64` → `ret`.
   - On two distinct live `rc = 1` heap cells (`a0 = 0 ≠ 1 = a1`), `pipeOwnAdm` holds and
     `OmniEval` frees both input cells and returns a fresh boxed `UInt64` at address `2`.
   - On an aliased pointer (`a0 = a1 = 0`) with `rc = 1` (a C `lean_dec_ref` use-after-free),
     `pipeOwnAdm` rejects the call (`pc = 2 ≠ 1 = rc`) and `OmniEval` is dynamically stuck
     when unboxing the second parameter after the first `rcDec` erases cell `0`.
-/

namespace LeanNative.Proofs.Continuity

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Semantics
open LeanNative.Proofs.Passes.InlOwn
open LeanNative.Proofs.Passes.Own
open LeanNative.Proofs.Passes.HeapRename
open LeanNative.Proofs.Passes.ValNorm
open LeanNative.Proofs.Passes.AiPccJoinProofs (i64_clamp obsClosed_word)
open LeanNative.Proofs.Lowering.LowerSim

/-! ## 1. Unboxed two-`i64` parameter admission & duplicate-identifier rejection -/

/-- Entry variable environment produced by `bindParamList [p, q] [.word .i64 x, .word .i64 y] []`. -/
def twoWordEnv (i j : VarId) (x y : BitVec 64) : VarEnv :=
  (VarEnv.bind [] i (.word .i64 x)).bind j (.word .i64 y)

/-- Discharges all entry premises (`bindParamList`, `pipeOwnAdm`, `ArgsLL`, `ArgsNorm`, `ObsClosed`)
    shared by two-`i64` functions for arbitrary 64-bit words `x, y`. -/
theorem twoWordAdmission (fn : String) (p q : Param)
    (hp : p.ty = .scalar .i64) (hq : q.ty = .scalar .i64) (hne : p.id ≠ q.id)
    (x y : BitVec 64) :
    bindParamList [p, q] [.word .i64 x, .word .i64 y] [] =
      some (twoWordEnv p.id q.id x y) ∧
    pipeOwnAdm fn [p, q] [] (twoWordEnv p.id q.id x y) ({} : Heap) ∧
    ArgsLL [p, q] [.word .i64 x, .word .i64 y] [.bits .i64 x, .bits .i64 y] ∧
    ArgsNorm [.word .i64 x, .word .i64 y] ∧
    (∀ w : BitVec 64, ObsClosed [] (fun v _ => v = .word .i64 w)) ∧
    (twoWordEnv p.id q.id x y).lookup? p.id = some (.word .i64 x) ∧
    (twoWordEnv p.id q.id x y).lookup? q.id = some (.word .i64 y) := by
  let env := twoWordEnv p.id q.id x y
  have hx : env.lookup? p.id = some (.word .i64 x) := by
    simp [env, twoWordEnv, lookup_bind, hne]
  have hy : env.lookup? q.id = some (.word .i64 y) := by
    simp [env, twoWordEnv, lookup_bind]
  have other (i : VarId) (hi : i ≠ p.id) (hj : i ≠ q.id) : env.lookup? i = none := by
    have empty : VarEnv.lookup? [] i = none := rfl
    simp only [env, twoWordEnv, lookup_bind, hi, hj, ↓reduceIte, empty]
  have noPtr (i : VarId) (a : Addr) : env.lookup? i ≠ some (.ptr a) := by
    by_cases hi : i = p.id
    · simp [hi, hx]
    · by_cases hj : i = q.id
      · simp [hj, hy]
      · simp [other i hi hj]
  have wf : HeapWF ({} : Heap) := callAdm_empty.1.1
  have bounded : ∀ i a, env.lookup? i = some (.ptr a) → a < ({} : Heap).nextAddr :=
    fun i a h => (noPtr i a h).elim
  have norm : EnvNorm env := by
    unfold env twoWordEnv
    apply bind_norm
    · apply bind_norm
      · simp [EnvNorm]
      · exact i64_clamp x
    · exact i64_clamp y
  have own : ownAdm fn [p, q] [] env {} := by
    refine ⟨wf, bounded, by simp, [], ?_, by simp, ?_, ?_, ?_⟩
    · refine ⟨wf.1, wf.2.1, fun _ => ?_⟩
      simp [ownedVals, hp, hq, pc, refs, refsL, rcOf, Heap.lookup?]
    · simp [hp, hq]
    · exact fun r _ _ => noPtr r.id
    · simp [hp, hq]
  have present : ∀ r ∈ [p, q], env.lookup? r.id ≠ none := by
    intro r hr
    rcases List.mem_cons.mp hr with hr | hr
    · simp [hr, hx]
    · simp [List.mem_singleton.mp hr, hy]
  have adm : pipeOwnAdm fn [p, q] [] env {} := by
    refine ⟨⟨own, callAdm_empty.2.1, ?_, present⟩, ⟨wf, bounded, by simp, norm, ?_⟩⟩
    · intro i hi
      exact other i (fun e => hi (by simp [e])) (fun e => hi (by simp [e]))
    · simp [HeapNorm]
  have ll (w : BitVec 64) : ValLL (.scalar .i64) (.word .i64 w) (.bits .i64 w) := by
    have roundtrip : BitVec.ofNat 64 w.toNat = w := by
      simp [BitVec.ofNat_toNat]
    refine ⟨rfl, ?_⟩
    change LeanNative.Backend.LLVMAst.LLVMVal.bits .i64 w = .bits .i64 (BitVec.ofNat 64 w.toNat)
    rw [roundtrip]
  refine ⟨rfl, adm, ?_, ?_, obsClosed_word, hx, hy⟩
  · change ValLL p.ty (.word .i64 x) (.bits .i64 x) ∧
      ValLL q.ty (.word .i64 y) (.bits .i64 y) ∧ True
    rw [hp, hq]
    exact ⟨ll x, ll y, trivial⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact i64_clamp x
    · obtain rfl := List.mem_singleton.mp hv
      exact i64_clamp y

/-- Duplicate parameter identifiers fail the static ownership check (`= none`). -/
theorem twoWordDuplicateRejected (p q : Param) (heq : p.id = q.id) :
    bindParams ([], [], []) [p, q] = none := by
  simp [bindParams, fresh, lk, List.find?, heq]

/-! ## 2. Boxed two-object heap admission & RC-aliasing use-after-free rejection -/

/-- Canonical two-object owned parameter list `(v0 : @&? false obj, v1 : @&? false obj)`. -/
def boxedTwoObjParams : List Param :=
  [{ id := 0, name := "v0", ty := .obj, borrow := false },
   { id := 1, name := "v1", ty := .obj, borrow := false }]

/-- Exact `LNIR0.Code` body emitted by `LCNFIngest` for `l_rotl64Sip___boxed`,
    `l_sipRoundV0___boxed`, and `l_sipRoundV1___boxed`. -/
def boxedTwoI64Body (callee : String) : Code :=
  .letOp 2 (.scalar .i64) (.projScalar 0 .i64) [0]
    (.rcDec 0 1
      (.letOp 3 (.scalar .i64) (.projScalar 0 .i64) [1]
        (.rcDec 1 1
          (.call 4 (.scalar .i64) callee [2, 3]
            (.alloc 5 0 [] [(4, .i64)] (.ret 5))))))

/-- One live `rc = 1` boxed `UInt64` heap cell. -/
def boxedU64Cell (w : BitVec 64) : HeapObj :=
  { rc := 1, tag := 0, objs := [], scalars := [(.i64, w)] }

/-- Heap containing two distinct `rc = 1` boxed `UInt64` objects at addresses `0` and `1`. -/
def twoBoxedHeap (w0 w1 : BitVec 64) : Heap :=
  { cells := [(0, boxedU64Cell w0), (1, boxedU64Cell w1)], nextAddr := 2 }

/-- Environment binding parameter `0 ↦ .ptr 0` and parameter `1 ↦ .ptr 1` (distinct cells). -/
def twoBoxedDistinctEnv : VarEnv :=
  (VarEnv.bind [] 0 (.ptr 0)).bind 1 (.ptr 1)

/-- Heap containing a single `rc = 1` boxed `UInt64` object at address `0`. -/
def oneBoxedHeap (w : BitVec 64) : Heap :=
  { cells := [(0, boxedU64Cell w)], nextAddr := 1 }

/-- Environment aliasing both owned parameters `0 ↦ .ptr 0` and `1 ↦ .ptr 0`. -/
def twoBoxedAliasedEnv : VarEnv :=
  (VarEnv.bind [] 0 (.ptr 0)).bind 1 (.ptr 0)

private theorem twoBoxedHeap_lookup {w0 w1 : BitVec 64} {a : Addr} {o : HeapObj}
    (h : (twoBoxedHeap w0 w1).lookup? a = some o) :
    (a = 0 ∧ o = boxedU64Cell w0) ∨ (a = 1 ∧ o = boxedU64Cell w1) := by
  unfold Heap.lookup? twoBoxedHeap at h
  by_cases ha0 : a = 0
  · subst ha0
    simp at h
    exact Or.inl ⟨rfl, h.2.symm⟩
  · have hb0 : (0 == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm ha0)
    by_cases ha1 : a = 1
    · subst ha1
      simp [List.find?, hb0] at h
      exact Or.inr ⟨rfl, h.2.symm⟩
    · have hb1 : (1 == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm ha1)
      simp [List.find?, hb0, hb1] at h

/-- **Two-object boxed ownership admission (`a0 = 0 ≠ 1 = a1`, each `rc = 1`).** -/
theorem twoBoxedWordAdmission (fn : String) (w0 w1 : BitVec 64) :
    pipeOwnAdm fn boxedTwoObjParams [] twoBoxedDistinctEnv (twoBoxedHeap w0 w1) := by
  have hWF : HeapWF (twoBoxedHeap w0 w1) := by
    refine ⟨fun c hc => ?_, by simp [KeysNodup, twoBoxedHeap], fun a ha => ?_, fun a o ho b hb => ?_⟩
    · simp [twoBoxedHeap] at hc
      rcases hc with rfl | rfl <;> simp [boxedU64Cell]
    · cases h : (twoBoxedHeap w0 w1).lookup? a with
      | none => simp [Heap.isLive, h] at ha
      | some o =>
        rcases twoBoxedHeap_lookup h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [twoBoxedHeap]
    · rcases twoBoxedHeap_lookup ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [boxedU64Cell] at hb
  have hBounded : ∀ x a, twoBoxedDistinctEnv.lookup? x = some (.ptr a) →
      a < (twoBoxedHeap w0 w1).nextAddr := by
    intro x a hx
    by_cases hx1 : x = 1
    · subst hx1
      simp [twoBoxedDistinctEnv, lookup_bind] at hx
      subst hx
      simp [twoBoxedHeap]
    · by_cases hx0 : x = 0
      · subst hx0
        simp [twoBoxedDistinctEnv, lookup_bind] at hx
        subst hx
        simp [twoBoxedHeap]
      · have hb1 : (1 == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hx1)
        have hb0 : (0 == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hx0)
        simp [twoBoxedDistinctEnv, VarEnv.bind, VarEnv.lookup?, List.find?, hb1, hb0] at hx
  refine ⟨⟨⟨hWF, hBounded, by simp, [],
    ⟨hWF.1, hWF.2.1, fun a => ?_⟩,
    by simp, by simp [boxedTwoObjParams], by simp [boxedTwoObjParams],
    by simp [boxedTwoObjParams, twoBoxedDistinctEnv, lookup_bind, ObjShaped]⟩,
    fun c o ho v hv => by
      rcases twoBoxedHeap_lookup ho with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [boxedU64Cell] at hv,
    fun x hx => ?_,
    by simp [boxedTwoObjParams, twoBoxedDistinctEnv, lookup_bind]⟩,
    hWF, hBounded, by simp,
    fun p hp => ?_,
    fun c hc v hv => ?_⟩
  · by_cases ha0 : a = 0
    · subst ha0
      simp [ownedVals, boxedTwoObjParams, twoBoxedDistinctEnv, lookup_bind,
        pc, refs, refsL, rcOf, twoBoxedHeap, boxedU64Cell, Heap.lookup?]
    · by_cases ha1 : a = 1
      · subst ha1
        simp [ownedVals, boxedTwoObjParams, twoBoxedDistinctEnv, lookup_bind,
          pc, refs, refsL, rcOf, twoBoxedHeap, boxedU64Cell, Heap.lookup?, List.find?]
      · have hb0 : (0 == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm ha0)
        have hb1 : (1 == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm ha1)
        simp [ownedVals, boxedTwoObjParams, twoBoxedDistinctEnv, lookup_bind,
          pc, refs, refsL, rcOf, twoBoxedHeap, boxedU64Cell, Heap.lookup?, List.find?,
          hb0, hb1]
        exact ⟨Ne.symm ha0, Ne.symm ha1⟩
  · have hx0 : x ≠ 0 := fun e => hx (by simp [boxedTwoObjParams, e])
    have hx1 : x ≠ 1 := fun e => hx (by simp [boxedTwoObjParams, e])
    have hb1 : (1 == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hx1)
    have hb0 : (0 == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hx0)
    simp [twoBoxedDistinctEnv, VarEnv.bind, VarEnv.lookup?, List.find?, hb1, hb0]
  · simp [twoBoxedDistinctEnv, VarEnv.bind] at hp
    rcases hp with rfl | rfl <;> simp [LeanNative.Proofs.Passes.ValNorm.ValNorm]
  · simp [twoBoxedHeap] at hc
    rcases hc with rfl | rfl <;> simp [boxedU64Cell] at hv

/-- **Successful `OmniEval` execution of `boxedTwoI64Body` on two distinct `rc = 1` cells:**
    unboxes `w0` and `w1`, frees cells `0` and `1`, invokes the unboxed scalar `callee`, and
    allocates a fresh boxed `UInt64` result cell at address `2`. -/
theorem boxedTwoI64Body_omni_distinct {prog : ProgEnv} {callee : String} {d : Decl}
    (w0 w1 res : BitVec 64)
    (hFind : prog.decls.find? (·.name == callee) = some d)
    (hParams : d.params = [{ id := 0, name := "v0", ty := .scalar .i64 },
                           { id := 1, name := "v1", ty := .scalar .i64 }] ∨
               ∃ n0 n1 b0 b1,
                 d.params = [{ id := 0, name := n0, ty := .scalar .i64, borrow := b0 },
                             { id := 1, name := n1, ty := .scalar .i64, borrow := b1 }])
    (hCallee : OmniEval prog (twoWordEnv 0 1 w0 w1) [] { cells := [], nextAddr := 2 } d.body
      (fun v h => v = .word .i64 res ∧ h = { cells := [], nextAddr := 2 })) :
    OmniEval prog twoBoxedDistinctEnv [] (twoBoxedHeap w0 w1) (boxedTwoI64Body callee)
      (fun v h => v = .ptr 2 ∧
        h = { cells := [(2, boxedU64Cell res)], nextAddr := 3 } ∧
        denote h v = some (.node 0 [] [(.i64, res)])) := by
  have hBindCallee : bindParamList d.params [.word .i64 w0, .word .i64 w1] [] =
      some (twoWordEnv 0 1 w0 w1) := by
    rcases hParams with hp | ⟨_, _, _, _, hp⟩ <;> rw [hp] <;> rfl
  refine OmniEval.letOp (argVals := [.ptr 0]) (v := .word .i64 w0)
    (by simp [twoBoxedDistinctEnv, lookup_bind])
    (by simp [evalPrimOp, twoBoxedHeap, Heap.lookup?, boxedU64Cell, lookupScalarAtByte?, i64_clamp]) ?_
  refine OmniEval.rcDec (v := .ptr 0)
    (h' := { cells := [(1, boxedU64Cell w1)], nextAddr := 2 })
    (by simp [twoBoxedDistinctEnv, lookup_bind])
    (by simp [heapRcDec, twoBoxedHeap, boxedU64Cell, Heap.lookup?,
          heapRcDecAux, heapRcDecList, Heap.eraseCell]) ?_
  refine OmniEval.letOp (argVals := [.ptr 1]) (v := .word .i64 w1)
    (by simp [twoBoxedDistinctEnv, lookup_bind])
    (by simp [evalPrimOp, Heap.lookup?, boxedU64Cell, lookupScalarAtByte?, i64_clamp]) ?_
  refine OmniEval.rcDec (v := .ptr 1)
    (h' := { cells := [], nextAddr := 2 })
    (by simp [twoBoxedDistinctEnv, lookup_bind])
    (by simp [heapRcDec, boxedU64Cell, Heap.lookup?,
          heapRcDecAux, heapRcDecList, Heap.eraseCell]) ?_
  refine OmniEval.callInternal (d := d) (argVals := [.word .i64 w0, .word .i64 w1])
    (Qmid := fun v h => v = .word .i64 res ∧ h = { cells := [], nextAddr := 2 })
    (by simp [twoBoxedDistinctEnv, lookup_bind]) hFind hBindCallee hCallee ?_
  intro vMid hMid ⟨hvMid, hhMid⟩
  subst hvMid
  subst hhMid
  refine OmniEval.alloc (objVals := []) (scPairs := [(.i64, res)]) (v := .ptr 2)
    (h' := { cells := [(2, boxedU64Cell res)], nextAddr := 3 })
    rfl (by simp [lookup_bind, i64_clamp])
    (by simp [heapAlloc, Heap.writeCell, boxedU64Cell]) ?_
  refine OmniEval.ret (v := .ptr 2) (by simp [lookup_bind]) rfl ?_
  refine ⟨rfl, rfl, ?_⟩
  simp [denote, denoteAux, denoteListAux, Heap.lookup?, boxedU64Cell]

/-- **Two-sided RC-aliasing rejection (`a0 = a1 = 0` at `rc = 1`):**
    1. `pipeOwnAdm` statically rejects the aliased call (`pc = 2 ≠ 1 = rc`).
    2. `OmniEval` is dynamically stuck on `boxedTwoI64Body` after the first `rcDec` erases cell `0`
       (mirroring the C `lean_dec_ref` use-after-free). -/
theorem twoBoxedAliasedRc1_rejected (fn callee : String) (w : BitVec 64)
    (prog : ProgEnv) (Q : Val → Heap → Prop) :
    ¬ pipeOwnAdm fn boxedTwoObjParams [] twoBoxedAliasedEnv (oneBoxedHeap w) ∧
    ¬ OmniEval prog twoBoxedAliasedEnv [] (oneBoxedHeap w) (boxedTwoI64Body callee) Q := by
  refine ⟨?_, ?_⟩
  · intro hAdm
    rcases hAdm with ⟨⟨⟨_, _, _, roots, hRc, _, _, _, _⟩, _, _, _⟩, _⟩
    have hLe := hRc.2.2 0
    rw [pc_append] at hLe
    have hOwned : pc 0 (ownedVals boxedTwoObjParams twoBoxedAliasedEnv) = 2 := rfl
    have hRc0 : rcOf (oneBoxedHeap w) 0 = 1 := rfl
    omega
  · intro hO
    cases hO with
    | letOp ha0 hp0 hO1 =>
      have ha0' : ([0] : List VarId).mapM twoBoxedAliasedEnv.lookup? = some [Val.ptr 0] := by
        simp [twoBoxedAliasedEnv, lookup_bind]
      rw [ha0'] at ha0
      injection ha0 with ha0
      subst ha0
      have hp0' : evalPrimOp (.projScalar 0 .i64) [Val.ptr 0] (oneBoxedHeap w) =
          some (Val.word .i64 w) := by
        simp [evalPrimOp, oneBoxedHeap, Heap.lookup?, boxedU64Cell, lookupScalarAtByte?, i64_clamp]
      rw [hp0'] at hp0
      injection hp0 with hp0
      subst hp0
      cases hO1 with
      | rcDec hv0 hdec0 hO2 =>
        have hv0' : (twoBoxedAliasedEnv.bind 2 (Val.word .i64 w)).lookup? 0 = some (Val.ptr 0) := by
          simp [twoBoxedAliasedEnv, lookup_bind]
        rw [hv0'] at hv0
        injection hv0 with hv0
        subst hv0
        have hdec0' : heapRcDec (oneBoxedHeap w) (Val.ptr 0) 1 =
            some ({ cells := [], nextAddr := 1 } : Heap) := by
          simp [heapRcDec, oneBoxedHeap, boxedU64Cell, Heap.lookup?,
            heapRcDecAux, heapRcDecList, Heap.eraseCell]
        rw [hdec0'] at hdec0
        injection hdec0 with hdec0
        subst hdec0
        cases hO2 with
        | letOp ha1 hp1 _ =>
          have ha1' : ([1] : List VarId).mapM
              (twoBoxedAliasedEnv.bind 2 (Val.word .i64 w)).lookup? = some [Val.ptr 0] := by
            simp [twoBoxedAliasedEnv, lookup_bind]
          rw [ha1'] at ha1
          injection ha1 with ha1
          subst ha1
          simp [evalPrimOp, Heap.lookup?] at hp1

end LeanNative.Proofs.Continuity
