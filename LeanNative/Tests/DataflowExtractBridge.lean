import LeanNative.Proofs.Dataflow.SourceReify

/-! Elaborated definitions bridged to the extracted plan through their actual Lean denotation.
Each `#dataflow_bridge` emits kernel-checked `dataflow_denote`, `dataflow_extracts` and
`dataflow_sound`; the theorems below instantiate them at concrete plans for every `n`. -/

namespace LeanNative.Tests.DataflowExtractBridge
open LeanNative.Dataflow Extract Source

def original (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => a + UInt64.ofNat i * UInt64.ofNat i) 7

def shifted (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => a + (UInt64.ofNat i * UInt64.ofNat i + 3)) 17

def subtracted (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => a - UInt64.ofNat i * UInt64.ofNat i) 17

def paired (n : UInt64) : List UInt64 × (List UInt64 × UInt64) :=
  ((List.range n.toNat).map (fun i => UInt64.ofNat i * UInt64.ofNat i + 3),
   (List.range n.toNat).scanl (fun a i => a - UInt64.ofNat i) 7,
   (List.range n.toNat).foldl (fun a i => a + UInt64.ofNat i) 7)

def mapped (n : UInt64) : UInt64 :=
  ((List.range n.toNat).map (fun i => UInt64.ofNat i * UInt64.ofNat i)).foldl
    (fun a x => a + x) 7

def zipped (n : UInt64) : UInt64 :=
  (List.zipWith (fun x y => x - y)
    ((List.range n.toNat).map (fun i => UInt64.ofNat i * UInt64.ofNat i))
    ((List.range n.toNat).map (fun i => UInt64.ofNat i))).foldl (fun a x => a - x) 17

def product (n : UInt64) : UInt64 :=
  ((List.range n.toNat).map (fun i => UInt64.ofNat i * UInt64.ofNat i + 3)).foldl
    (fun a x => a * x) 2

def xored (n : UInt64) : UInt64 :=
  ((List.range n.toNat).map (fun i => UInt64.ofNat i)).foldl (fun a x => a ^^^ x) 5

def reverseSum (n : UInt64) : UInt64 :=
  ((List.range n.toNat).map (fun i => UInt64.ofNat i)).foldl (fun a x => x + a) 7

#dataflow_bridge original
#dataflow_bridge shifted
#dataflow_bridge subtracted
#dataflow_bridge paired
#dataflow_bridge mapped
#dataflow_bridge zipped
#dataflow_bridge product
#dataflow_bridge xored

private def reverseAdd : UserMonoid UInt64 :=
  ⟨⟨fun a b => b + a⟩, 0,
    ⟨fun a b c => (UInt64.add_assoc c b a).symm, fun a => by simp, fun a => by simp⟩⟩

private def reverseLookup (e : Lean.Expr) : Option (UserMonoid UInt64) :=
  match binary? e with
  | some (.u64Add, .bvar 0, .bvar 1) => some reverseAdd
  | _ => none

/-- The extension must certify its reducer against the core callback meaning. -/
theorem reverseLookup_certified : Certified reverseLookup := by
  intro e m h
  unfold reverseLookup at h
  split at h <;> try contradiction
  cases h
  rename_i eq
  rw [callback]
  · simp [eq, callback, reverseAdd]
  all_goals intro he; subst e; contradiction

def extended : Reducers where
  lookup := reverseLookup
  certified := reverseLookup_certified

theorem extended_sound : extended.Sound := extended.sound

#dataflow_bridge reverseSum using extended, extended_sound

/-! The bridged theorems, at concrete plans and arbitrary `n`. -/

theorem original_plan (n : UInt64) : some (.scalar (original n)) =
    ResultRel (evalPlan (.fusedMapReduce n 7 .square .u64Add)) :=
  original.dataflow_sound n _ rfl

theorem shifted_plan (n : UInt64) : some (.scalar (shifted n)) =
    ResultRel (evalPlan (.fusedMapReduce n 17 (.squarePlus 3) .u64Add)) :=
  shifted.dataflow_sound n _ rfl

theorem subtracted_plan (n : UInt64) : some (.scalar (subtracted n)) =
    ResultRel (evalPlan (.fusedMapReduce n 17 .square .u64Sub)) :=
  subtracted.dataflow_sound n _ rfl

theorem paired_plan (n : UInt64) :
    some (.pair (.vector (paired n).1) (.pair (.vector (paired n).2.1) (.scalar (paired n).2.2))) =
      ResultRel (evalPlan (.taskPair (.rangeMap n (.squarePlus 3))
        (.taskPair (.prefixScan n 7 .u64Sub) (.rangeReduce n 7 .u64Add)))) :=
  paired.dataflow_sound n _ rfl

theorem mapped_plan (n : UInt64) : some (.scalar (mapped n)) =
    ResultRel (evalPlan (.fusedMapReduce n 7 .square .u64Add)) :=
  mapped.dataflow_sound n _ rfl

theorem zipped_plan (n : UInt64) : some (.scalar (zipped n)) =
    ResultRel (evalPlan (.zipMapReduce n 17 .square .index .u64Sub .u64Sub)) :=
  zipped.dataflow_sound n _ rfl

theorem product_plan (n : UInt64) : some (.scalar (product n)) =
    ResultRel (evalPlan (.fusedMapReduce n 2 (.squarePlus 3) .u64Mul)) :=
  product.dataflow_sound n _ rfl

theorem xored_plan (n : UInt64) : some (.scalar (xored n)) =
    ResultRel (evalPlan (.fusedMapReduce n 5 .index .u64Xor)) :=
  xored.dataflow_sound n _ rfl

/-- Plain `UInt64` equations with no `Value` wrapper. -/
theorem original_eq (n : UInt64) : original n = fusedMapReduce n 7 .square .u64Add := by
  simpa [evalPlan, ResultRel] using original_plan n

theorem zipped_eq (n : UInt64) : zipped n = (List.range n.toNat).foldl (fun a i =>
    a - (UInt64.ofNat i * UInt64.ofNat i - UInt64.ofNat i)) 17 := by
  simpa [evalPlan, ResultRel, ScalarFn1.eval, ReduceOp.eval] using zipped_plan n

theorem reverseSum_eq (n : UInt64) (df : DataflowPlan)
    (h : LeanNative.Dataflow.extract (reverseSum.dataflowSource.kernel `n true) n extended = some df) :
    some (.scalar (reverseSum n)) = ResultRel (evalPlan df) :=
  reverseSum.dataflow_sound n df h

example : (LeanNative.Dataflow.extract (reverseSum.dataflowSource.kernel `n true) 3).isNone := rfl

/-! The generated `Expr` is the elaborated value, compared strictly. -/

open Lean in
run_cmd do
  for (name, src) in [(``original, original.dataflowSource), (``paired, paired.dataflowSource),
      (``zipped, zipped.dataflowSource), (``reverseSum, reverseSum.dataflowSource)] do
    let some (.defnInfo d) := (← getEnv).find? name | throwError "missing {name}"
    unless (src.kernel `n true).equal d.value do throwError "quotation drift for {name}"

/-! Mutant extractors violate the bridged denotation directly. -/

def extractDropDepMutant (e : Lean.Expr) (n : UInt64) : Option DataflowPlan := do
  match ← recognize? e with
  | .foldl (.map f) z _ => return .seqLoopFallback n (← literal? z) (fun _ i => f.eval i)
  | k => return (← Extract.extract k) n

def extractReplicateInitMutant (e : Lean.Expr) (n : UInt64) : Option DataflowPlan := do
  match ← recognize? e with
  | .foldl (.map f) z op =>
    let init ← literal? z
    return .seqLoopFallback n 0 (fun a i => op.eval a (op.eval init (f.eval i)))
  | k => return (← Extract.extract k) n

theorem dropDep_counterexample : ∃ df,
    extractDropDepMutant (original.dataflowSource.kernel `n true) 4 = some df ∧
    some (.scalar (original 4)) ≠ ResultRel (evalPlan df) :=
  ⟨.seqLoopFallback 4 7 (fun _ i => i * i), rfl, by decide⟩

theorem replicateInit_counterexample : ∃ df,
    extractReplicateInitMutant (original.dataflowSource.kernel `n true) 4 = some df ∧
    some (.scalar (original 4)) ≠ ResultRel (evalPlan df) :=
  ⟨.seqLoopFallback 4 0 (fun a i => a + (7 + i * i)), rfl, by decide⟩

/-- A wrong reification is rejected by the kernel, not by the reifier. -/
example : True := by
  fail_if_success
    have : ∀ n, original n = Src.denote (.foldl `a `i (.sub .square) 7) n := fun _ => rfl
  trivial

/-! Fail-closed: effects, foreign instances and unextracted shapes produce no theorem. -/

def traced (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl
    (fun a i => dbgTrace "effect" fun _ => a + UInt64.ofNat i * UInt64.ofNat i) 7

def tracedZip (n : UInt64) : UInt64 :=
  (List.zipWith (fun x y => dbgTrace "effect" fun _ => x + y)
    ((List.range n.toNat).map (fun i => UInt64.ofNat i))
    ((List.range n.toNat).map (fun i => UInt64.ofNat i))).foldl (fun a x => a + x) 7

@[instance_reducible] private def wrongAddition : HAdd UInt64 UInt64 UInt64 := ⟨fun x y => x - y⟩

def wrongInstance (n : UInt64) : UInt64 :=
  ((List.range n.toNat).map (fun i => UInt64.ofNat i)).foldl
    (fun a x => @HAdd.hAdd UInt64 UInt64 UInt64 wrongAddition a x) 7

def scannedSquares (n : UInt64) : List UInt64 :=
  (List.range n.toNat).scanl (fun a i => a + UInt64.ofNat i * UInt64.ofNat i) 7

def twoArgs (n m : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => a + UInt64.ofNat i) m

/-- error: #dataflow_bridge: LeanNative.Tests.DataflowExtractBridge.traced is outside the source fragment -/
#guard_msgs in #dataflow_bridge traced

/-- error: #dataflow_bridge: LeanNative.Tests.DataflowExtractBridge.tracedZip is outside the source fragment -/
#guard_msgs in #dataflow_bridge tracedZip

/-- error: #dataflow_bridge: the quoted source differs from the value of LeanNative.Tests.DataflowExtractBridge.wrongInstance -/
#guard_msgs in #dataflow_bridge wrongInstance

/-- error: #dataflow_bridge: extract rejects LeanNative.Tests.DataflowExtractBridge.scannedSquares -/
#guard_msgs in #dataflow_bridge scannedSquares

/-- error: #dataflow_bridge: LeanNative.Tests.DataflowExtractBridge.twoArgs is outside the source fragment -/
#guard_msgs in #dataflow_bridge twoArgs

-- `reverseSum` reduces with a user reducer only; the default extractor rejects it.
/-- error: #dataflow_bridge: extract rejects LeanNative.Tests.DataflowExtractBridge.reverseSum -/
#guard_msgs in #dataflow_bridge reverseSum

/-- info: 'LeanNative.Dataflow.Source.extract_denote_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.Source.extract_denote_sound
/-- info: 'LeanNative.Dataflow.Source.extract_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.Source.extract_bridge
/-- info: 'LeanNative.Tests.DataflowExtractBridge.paired_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms paired_plan
/-- info: 'LeanNative.Tests.DataflowExtractBridge.reverseSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reverseSum_eq

end LeanNative.Tests.DataflowExtractBridge
