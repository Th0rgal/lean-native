import LeanNative.Dataflow.LowerSimd
import LeanNative.Proofs.Dataflow.ScheduleSoundness
import LeanNative.Proofs.SimdLoweringProofs
import LeanNative.Semantics.OmniEval
import LeanNative.Proofs.Passes.F2SimdProofs

namespace LeanNative.Dataflow

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Backend.SimdLower LeanNative.Backend.LLVMAst
open LeanNative.Proofs.SimdLowering LeanNative.Semantics.Wave2Specs
open LeanNative.Certs.F2Simd

def word (x : UInt64) := Val.word .i64 x.toBitVec

def returns (x : UInt64) (v : Val) (h : Heap) := v = word x ∧ h = {}

def Runs (body : Code) (x : UInt64) := OmniEval {} [] [] {} body (returns x)

private theorem clamp64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := BitVec.and_allOnes

private theorem lit64 (x : UInt64) : evalLit (.word .i64 x.toBitVec) = word x := by
  simp [evalLit, word, clamp64]

private theorem add64 (x y : UInt64) :
    evalPrimOp (.add .i64) [word x, word y] {} = some (word (x+y)) := by
  change some (Val.word .i64 (ScalarTy.i64.clamp (x.toBitVec + y.toBitVec))) = _
  rw [clamp64]
  rfl

private theorem mul64 (x : UInt64) :
    evalPrimOp (.mul .i64) [word x, word x] {} = some (word (x*x)) := by
  change some (Val.word .i64 (ScalarTy.i64.clamp (x.toBitVec * x.toBitVec))) = _
  rw [clamp64]
  rfl

def squareStep (z : UInt64) (i : Nat) := z + UInt64.ofNat i * UInt64.ofNat i

private theorem loopSound (hi : UInt64) (i len : Nat) (z : UInt64)
    (bound : i + len = hi.toNat) :
    OmniEval {} [(1,word z),(0,word (UInt64.ofNat i))]
      [.mk 0 loopParams [] [] (squareLoop hi)] {} (squareLoop hi)
      (returns ((List.range' i len).foldl squareStep z)) := by
  induction len generalizing i z
  all_goals
    have small : i < UInt64.size := by have := hi.toNat_lt_size; omega
    have test : evalGuard (.wordUlt .i64 0 2)
        (VarEnv.bind [(1,word z),(0,word (UInt64.ofNat i))] 2 (word hi)) {} =
        some (decide (i < hi.toNat)) := by
      change some ((ScalarTy.i64.clamp (UInt64.ofNat i).toBitVec).ult
        (ScalarTy.i64.clamp hi.toBitVec)) = _
      rw [clamp64, clamp64]
      change some (decide ((UInt64.ofNat i).toNat < hi.toNat)) = _
      rw [show (UInt64.ofNat i).toNat = i from UInt64.toNat_ofNat_of_lt small]
    apply OmniEval.letLit
    rw [lit64]
  case zero =>
    rw [show decide (i < hi.toNat) = false by simp; omega] at test
    exact .guardFalse test (.ret rfl rfl ⟨rfl,rfl⟩)
  case succ k ih =>
    rw [show decide (i < hi.toNat) = true by simp; omega] at test
    refine .guardTrue test (.letOp rfl (mul64 (UInt64.ofNat i))
      (.letOp rfl (add64 z _) (.letLit ?_)))
    rw [lit64]
    refine .letOp rfl (add64 (UInt64.ofNat i) 1) ?_
    rw [List.range'_succ, List.foldl_cons]
    have next := ih (i+1) (squareStep z i) (by omega)
    rw [UInt64.ofNat_add] at next
    exact .jmp rfl rfl rfl next

theorem squareBodySound (lo hi z : UInt64) (h : lo.toNat ≤ hi.toNat) :
    Runs (squareBody lo hi z) ((List.range' lo.toNat (hi.toNat-lo.toNat)).foldl squareStep z) := by
  refine OmniEval.jp (.letLit (.letLit ?_))
  rw [lit64, lit64]
  have next := loopSound hi lo.toNat (hi.toNat-lo.toNat) z (by omega)
  rw [UInt64.ofNat_toNat] at next
  exact .jmp rfl rfl rfl next

theorem blockSound (n z : UInt64) (route : Nat) (hc : f2LaneCert route = true)
    (a b c d : UInt64) :
    VectorLoop.block ⟨n,z,4,route,lanewiseInstrs .mul .i64 4⟩ [a,b,c,d] =
      some [a*a,b*b,c*c,d*d] := by
  have lane : ∀ i, i < 4 → getLane 2 route i = i :=
    LeanNative.Proofs.Passes.F2Simd.checkBoundedUnary_sound
      (bound := 2^2) (f := getLane 2 route) (g := id) hc
  let xs := [a.toBitVec,b.toBitVec,c.toBitVec,d.toBitVec]
  have args : (List.range 4).map (fun i =>
      ([a,b,c,d][getLane 2 route i]?.getD 0).toBitVec) = xs := by
    rw [show List.range 4 = [0,1,2,3] by decide]
    simp only [List.map_cons, lane 0 (by decide), lane 1 (by decide), lane 2 (by decide),
      lane 3 (by decide)]
    rfl
  have run := lanewise_run .mul (t := .i64) (w := .i64) rfl 4 xs xs
  have read := readVec_of (t := .i64) (w := .i64) rfl
    (lookup_bind_self (binInitial .i64 xs xs) outReg
      (vecVal .i64 (List.zipWith (laneFn .mul .i64) xs xs))) (fun x _ => clamp64 x)
  change runSeq (binInitial .i64 xs xs) (lanewiseInstrs .mul .i64 4) = _ at run
  simp only [VectorLoop.block, args, run, Option.bind_eq_bind, Option.bind, read, Option.pure_def]
  simp only [xs, List.zipWith_cons_cons, List.zipWith_nil_left, laneFn, clamp64, List.map_cons]
  rfl

theorem vectorSound (n z : UInt64) (route : Nat) (hc : f2LaneCert route = true)
    (xs : List UInt64) (seed : UInt64) :
    VectorLoop.run ⟨n,z,4,route,lanewiseInstrs .mul .i64 4⟩ xs seed =
      some (xs.foldl (fun acc i => acc + i*i) seed) := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | a::b::c::d::rest =>
    rw [VectorLoop.run, blockSound n z route hc]
    exact vectorSound n z route hc rest ((((seed+a*a)+b*b)+c*c)+d*d)

theorem evalLowered_eq_evalPlan (n z : UInt64) (route : Nat) (hc : f2LaneCert route = true) :
    (VectorLoop.eval ⟨n,z,4,route,lanewiseInstrs .mul .i64 4⟩).map Result.scalar =
      some (evalPlan (.fusedMapReduce n z .square .u64Add)) := by
  rw [VectorLoop.eval, vectorSound n z route hc, List.foldl_map]
  rfl

/-- Workers run their own closed LNIR0 with identity seed. Dispatch joins
their results in descriptor order and uses the caller seed exactly once. -/
def Preserves (p : DataflowPlan) (out : Lowered) : Prop :=
  ∃ x, Result.scalar x = evalPlan p ∧ Runs (loweredBody out) x ∧
    match out with
    | .sequential _ => True
    | .multicore _ z ds =>
      ∃ value : ChunkDesc → UInt64, (∀ d ∈ ds, Runs d.body (value d)) ∧
        z + (ds.map value).foldl (· + ·) 0 = x
    | .simd _ v => v.eval = some x

theorem sequentialSound (n z : UInt64) :
    Runs (squareBody 0 n z) (fusedMapReduce n z .square .u64Add) := by
  have hb := squareBodySound 0 n z (by simp)
  simp only [UInt64.toNat_zero, Nat.sub_zero, ← List.range_eq_range'] at hb
  exact hb

theorem lowerChecked_seq_preserves (df : Code) (facts : AlgebraicFacts) (h : HardwareProfile)
    (n z : UInt64) :
    Preserves (.fusedMapReduce n z .square .u64Add)
      (lowerChecked df (.fusedMapReduce n z .square .u64Add) facts h .seq) := by
  exact ⟨_, rfl, sequentialSound n z, trivial⟩

private def partialSum (d : ChunkDesc) : UInt64 :=
  ((rangeChunk (d.lo,d.hi)).map (ScalarFn1.square.eval ∘ UInt64.ofNat)).foldl ReduceOp.u64Add.eval 0

theorem workerSound (d : ChunkDesc) (hd : validChunk d = true) : Runs d.body (partialSum d) := by
  simp only [validChunk, Bool.and_eq_true, decide_eq_true_eq] at hd
  have lo : (UInt64.ofNat d.lo).toNat = d.lo := UInt64.toNat_ofNat_of_lt (by omega)
  have hi : (UInt64.ofNat d.hi).toNat = d.hi := UInt64.toNat_ofNat_of_lt hd.2
  have hb := squareBodySound (UInt64.ofNat d.lo) (UInt64.ofNat d.hi) 0 (by omega)
  rw [lo, hi] at hb
  rw [partialSum, List.foldl_map]
  exact hb

theorem multicoreSound (n z : UInt64) (w : Nat) (hw : 1 ≤ w)
    (ok : (descriptors n.toNat w).all validChunk = true) :
    Preserves (.fusedMapReduce n z .square .u64Add)
      (.multicore (squareBody 0 n z) z (descriptors n.toNat w)) := by
  have he := chunkedSound n z .square .u64Add 0 addLaw w hw
  refine ⟨_, he, ?_, partialSum, fun d hd => workerSound d (List.all_eq_true.mp ok d hd), ?_⟩
  · change Result.scalar _ = Result.scalar (fusedMapReduce n z .square .u64Add) at he
    rw [Result.scalar.inj he]
    exact sequentialSound n z
  · simp only [descriptors, chunked, List.map_map]
    rfl

theorem lowered_of_illegal (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (hillegal : checkScheduleLegal p facts s = false) :
    lowerChecked df p facts h s = .sequential (reify df (some p)) := by
  simp [lowerChecked, hillegal]

theorem lowerChecked_illegal_is_reify (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (hillegal : checkScheduleLegal p facts s = false) :
    loweredBody (lowerChecked df p facts h s) = reify df (some p) := by
  rw [lowered_of_illegal df p facts h s hillegal, loweredBody]

theorem lowerCheckedSound (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) :
    lowerChecked df p facts h s = .sequential (reify df (some p)) ∨
    Preserves p (lowerChecked df p facts h s) := by
  unfold lowerChecked
  dsimp only
  split
  · exact .inl rfl
  next legal =>
    split
    · rename_i n z f op
      cases f <;> cases op <;> try exact .inl rfl
      cases s <;> try exact .inl rfl
      · exact .inr (lowerChecked_seq_preserves df facts h n z)
      · rename_i w
        simp only [checkScheduleLegal, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at legal
        simp only [lowerSeqBody]
        split
        · next ok => exact .inr (multicoreSound n z w legal.1.1 (Bool.and_eq_true_iff.mp ok).2)
        · exact .inl rfl
    · exact .inl rfl

theorem scalar_profile_no_vector (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (requested : Nat) (hscalar : h.simdLanes ≤ 1) :
    emitsVector (lowerSimd df p facts h requested) = false := by
  have no : lanesAgree h requested (squareSize p) = false := by
    simp [lanesAgree]
    omega
  simp [lowerSimd, specialize, no, emitsVector]

theorem mutant_lane_rejected_at_size (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat)
    (hdisagree : lanesAgree h requested (squareSize p) = false) :
    specialize df p facts h s requested route = .sequential (reify df (some p)) := by
  simp [specialize, hdisagree]

theorem specializeSoundAtSize (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat) :
    specialize df p facts h s requested route = .sequential (reify df (some p)) ∨
    (checkScheduleLegal p facts s = true ∧ lanesAgree h requested (squareSize p) = true ∧
      Preserves p (specialize df p facts h s requested route)) := by
  unfold specialize
  dsimp only
  split
  next ok =>
    simp only [Bool.and_eq_true] at ok
    have hw := ok.1.2
    simp only [lanesAgree, Bool.and_eq_true, beq_iff_eq] at hw
    have eq := hw.1.2
    subst requested
    split
    · rename_i n z
      refine .inr ⟨ok.1.1.1, ok.1.2, fusedMapReduce n z .square .u64Add, rfl, ?_, ?_⟩
      · exact sequentialSound n z
      · change VectorLoop.eval _ = _
        rw [VectorLoop.eval, vectorSound n z route ok.2, List.foldl_map]
        rfl
    · exact .inl rfl
  · exact .inl rfl

open LeanNative.Backend.SimdChoose

theorem lanesAgreeAtSize_iff (h : HardwareProfile) (requested : Nat) (n : Nat) :
    lanesAgree h requested n = true ↔
      requested = chosenWidth h n ∧
      payoffThreshold ≤ expectedPayoff (n / 4) requested ∧
      requested = 4 ∧ requested ≤ h.simdLanes := by
  simp [lanesAgree, and_assoc]

theorem payoffPrefix_eq (n : Nat) : payoffPrefix n = min (n / 4 + 1) 2 := by
  unfold payoffPrefix
  cases n / 4 with
  | zero => rw [chooseLanes]; rfl
  | succ k =>
    rw [chooseLanes, ite_eq_right (by omega), ite_eq_right (by decide), chooseLanes]
    split
    · omega
    · rw [ite_eq_left (by decide)]
      omega

theorem chosenWidth_iff (h : HardwareProfile) (n : Nat) :
    chosenWidth h n = 4 ↔
      4 ≤ h.simdLanes ∧ payoffThreshold ≤ expectedPayoff (n / 4) 4 := by
  simp [chosenWidth, payoffPrefix_eq, payoffThreshold, expectedPayoff]
  omega

/-- A profitable shape also passes the profile-only query. -/
theorem lanesAgree_profile (h : HardwareProfile) (requested n : Nat)
    (ok : lanesAgree h requested n = true) : lanesAgree h requested = true := by
  obtain ⟨_, _, rfl, wide⟩ := (lanesAgreeAtSize_iff h requested n).mp ok
  exact (lanesAgreeAtSize_iff h 4 8).mpr
    ⟨((chosenWidth_iff h 8).mpr ⟨wide, by decide⟩).symm, by decide, rfl, wide⟩

theorem lanesAgree_iff (h : HardwareProfile) (requested : Nat) :
    lanesAgree h requested = true ↔
      requested = chosenWidth h ∧
      expectedPayoff (min h.simdLanes 4) requested =
        expectedPayoff (min h.simdLanes 4) (min h.simdLanes 4) ∧
      requested = 4 ∧ requested ≤ h.simdLanes := by
  rw [lanesAgreeAtSize_iff]
  constructor
  · rintro ⟨eq, _, rfl, wide⟩
    exact ⟨eq, by rw [Nat.min_eq_right wide], rfl, wide⟩
  · rintro ⟨eq, _, rfl, wide⟩
    exact ⟨eq, by decide, rfl, wide⟩

theorem mutant_lane_rejected (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat)
    (hdisagree : lanesAgree h requested = false) :
    specialize df p facts h s requested route = .sequential (reify df (some p)) := by
  apply mutant_lane_rejected_at_size
  cases ok : lanesAgree h requested (squareSize p) with
  | false => rfl
  | true =>
    have yes := lanesAgree_profile h requested _ ok
    rw [hdisagree] at yes
    contradiction

theorem specializeSound (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat) :
    specialize df p facts h s requested route = .sequential (reify df (some p)) ∨
    (checkScheduleLegal p facts s = true ∧ lanesAgree h requested = true ∧
      Preserves p (specialize df p facts h s requested route)) := by
  exact (specializeSoundAtSize df p facts h s requested route).imp_right fun ok =>
    ⟨ok.1, lanesAgree_profile h requested _ ok.2.1, ok.2.2⟩

theorem chosenPayoff (h : HardwareProfile) (n : Nat) (ok : chosenWidth h n = 4) :
    payoffPrefix n ≤ n / 4 ∧ payoffThreshold ≤ expectedPayoff (payoffPrefix n) 4 ∧
    ∀ k < payoffPrefix n, expectedPayoff k 4 < payoffThreshold := by
  rw [chosenWidth_iff] at ok
  simp only [payoffPrefix_eq, payoffThreshold, expectedPayoff] at *
  refine ⟨by omega, by omega, fun k hk => by omega⟩

theorem wrongWidth_rejected (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat)
    (bad : requested ≠ chosenWidth h (squareSize p)) :
    specialize df p facts h s requested route = .sequential (reify df (some p)) := by
  apply mutant_lane_rejected_at_size
  simp [lanesAgree, bad]

/-- Even a legal four-lane proposal with a valid route cannot override payoff. -/
theorem unprofitable_rejected (df : Code) (facts : AlgebraicFacts) (h : HardwareProfile)
    (n z : UInt64) (bad : expectedPayoff (n.toNat / 4) 4 < payoffThreshold) :
    let p := DataflowPlan.fusedMapReduce n z .square .u64Add
    lowerSimd df p facts h 4 = .sequential (reify df (some p)) := by
  intro p
  apply mutant_lane_rejected_at_size
  simp [lanesAgree, p, squareSize, Nat.not_le.mpr bad]

theorem chooseLanes_at_cap (thr lanes : Nat) :
    chooseLanes lanes thr lanes lanes = lanes := by
  unfold chooseLanes
  simp

theorem reify_fallback_body (df : Code) (p : DataflowPlan) :
    loweredBody (.sequential (reify df (some p))) = df := rfl

theorem specialize_illegal (df : Code) (p : DataflowPlan) (facts : AlgebraicFacts)
    (h : HardwareProfile) (s : Schedule) (requested route : Nat)
    (bad : checkScheduleLegal p facts s = false) :
    specialize df p facts h s requested route = .sequential (reify df (some p)) := by
  simp [specialize, bad]

/-- The vector case is reachable when full blocks cover the payoff threshold. -/
theorem lowerSimd_preserves (df : Code) (facts : AlgebraicFacts)
    (h : HardwareProfile) (wide : 4 ≤ h.simdLanes) (n z : UInt64)
    (paid : payoffThreshold ≤ expectedPayoff (n.toNat / 4) 4) :
    let p := DataflowPlan.fusedMapReduce n z .square .u64Add
    emitsVector (lowerSimd df p facts h 4) = true ∧ Preserves p (lowerSimd df p facts h 4) := by
  intro p
  have lanes : lanesAgree h 4 (squareSize p) = true := by
    exact (lanesAgreeAtSize_iff h 4 (squareSize p)).mpr
      ⟨((chosenWidth_iff h _).mpr ⟨wide, paid⟩).symm, paid, rfl, wide⟩
  have emit : emitsVector (lowerSimd df p facts h 4) = true := by
    simp only [lowerSimd, specialize, p, checkScheduleLegal, lanes]
    rfl
  refine ⟨emit, ?_⟩
  rcases specializeSoundAtSize df p facts h .seq 4 identityRoute with fallback | ok
  · unfold lowerSimd at emit
    rw [fallback] at emit
    contradiction
  · exact ok.2.2

end LeanNative.Dataflow
