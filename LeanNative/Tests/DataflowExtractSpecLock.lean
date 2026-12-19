import LeanNative.Proofs.Dataflow.ExtractProofs
import LeanNative.Proofs.Dataflow.StreamFuseProofs

namespace LeanNative.Tests.DataflowExtract
open LeanNative.Dataflow Extract

private def seed : Lean.Expr :=
  .app (.app (.app (.const `OfNat.ofNat [.zero]) (.const `UInt64 [])) (.lit (.natVal 7)))
    (.app (.const `UInt64.instOfNat []) (.lit (.natVal 7)))

private def squares := Kernel.foldl (.map .square) seed .u64Add
private def env := exprEnv 4

example : ValRel env 4 := fun _ => rfl
example : Extract.extract squares = some (fun n => .fusedMapReduce n 7 .square .u64Add) := rfl
example : SourceEval squares env = some (.scalar 21) := by decide

def extractDropDepMutant : Kernel → Option (UInt64 → DataflowPlan)
  | .foldl (.map f) z _ => do
    let init ← literal? z
    return fun n => .seqLoopFallback n init (fun _ i => f.eval i)
  | k => Extract.extract k

def extractReplicateInitMutant : Kernel → Option (UInt64 → DataflowPlan)
  | .foldl (.map f) z op => do
    let init ← literal? z
    return fun n => .seqLoopFallback n 0 (fun a i => op.eval a (op.eval init (f.eval i)))
  | k => Extract.extract k

open Lean in
private def rawFoldBody (square : Bool) : Expr :=
  let w := mkConst ``UInt64
  let t := mkConst ``Nat
  let bin := fun fn inst base x y => mkApp6 (mkConst fn [.zero,.zero,.zero]) w w w
    (mkApp2 (mkConst inst [.zero]) w (mkConst base)) x y
  let i := mkApp (mkConst ``UInt64.ofNat) (mkBVar 0)
  let sq := bin ``HMul.hMul ``instHMul ``instMulUInt64 i i
  let rhs := bin ``HAdd.hAdd ``instHAdd ``instAddUInt64 (mkBVar 1) (if square then sq else i)
  let step := mkLambda `a .default w (mkLambda `i .default t rhs)
  let xs := mkApp (mkConst ``List.range) (mkApp (mkConst ``UInt64.toNat) (mkBVar 0))
  mkApp5 (mkConst ``List.foldl [.zero,.zero]) w t step seed xs

private def rawSquares := Lean.mkLambda `n .default (Lean.mkConst ``UInt64) (rawFoldBody true)
private def rawSum := Lean.mkLambda `n .default (Lean.mkConst ``UInt64) (rawFoldBody false)

open Lean in
private def rawPair : Expr :=
  let w := mkConst ``UInt64
  mkLambda `n .default w (mkApp4 (mkConst ``Prod.mk [.zero,.zero]) w w
    (rawFoldBody true) (rawFoldBody false))

theorem foldAsScan_counterexample :
    evalRecognizedExpr rawSum env ≠ ResultRel (evalPlan (.prefixScan 4 7 .u64Add)) := by decide

theorem swapPair_counterexample :
    evalRecognizedExpr rawPair env ≠ ResultRel (evalPlan (.taskPair
      (.rangeReduce 4 7 .u64Add) (.fusedMapReduce 4 7 .square .u64Add))) := by decide

example : evalRecognizedExpr rawPair env = some (.pair (.scalar 21) (.scalar 13)) := by decide

private theorem raw_recognized : recognize? rawSquares = some squares := by rfl

private theorem raw_eval : evalRecognizedExpr rawSquares env = SourceEval squares env :=
  recognize_sound noExtensions_sound raw_recognized (n := 4) (fun _ => rfl)

theorem dropDep_counterexample : ∃ df, extractDropDepMutant squares = some df ∧
    SourceEval squares env ≠ ResultRel (evalPlan (df 4)) ∧
    evalRecognizedExpr rawSquares env ≠ ResultRel (evalPlan (df 4)) := by
  refine ⟨fun n => .seqLoopFallback n 7 (fun _ i => i * i), rfl, ?_⟩
  rw [raw_eval]
  decide

theorem replicateInit_counterexample : ∃ df, extractReplicateInitMutant squares = some df ∧
    SourceEval squares env ≠ ResultRel (evalPlan (df 4)) ∧
    evalRecognizedExpr rawSquares env ≠ ResultRel (evalPlan (df 4)) := by
  refine ⟨fun n => .seqLoopFallback n 0 (fun a i => a + (7 + i * i)), rfl, ?_⟩
  rw [raw_eval]
  decide

private def custom := ReduceOp.custom ⟨fun a x => 2 * a + x⟩
private def tasks := Kernel.pair (.map .square) (.pair (.scanl seed .u64Add)
  (.pair (.foldl .range seed custom) (.foldl (.zipWith .index .square .u64Sub) seed .u64Add)))

#guard match Extract.extract tasks with
  | some df => ResultRel (evalPlan (df 3)) == some (.pair (.vector [0,1,4])
      (.pair (.vector [7,7,8,10]) (.pair (.scalar 60) (.scalar 5))))
  | none => false

private def effect := Lean.mkConst ``IO.println
#guard (Extract.extract (.pair squares (.unsupported effect))).isNone
#guard (Extract.extract (.scanl effect .u64Add)).isNone

def original (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => a + UInt64.ofNat i * UInt64.ofNat i) 7

def shifted (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => a + (UInt64.ofNat i * UInt64.ofNat i + 3)) 17

def shiftedSeven (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => a + (UInt64.ofNat i * UInt64.ofNat i + 3)) 7

def subtracted (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => a - UInt64.ofNat i * UInt64.ofNat i) 17

def paired (n : UInt64) : List UInt64 × (List UInt64 × UInt64) :=
  ((List.range n.toNat).map (fun i => UInt64.ofNat i * UInt64.ofNat i + 3),
   (List.range n.toNat).scanl (fun a i => a - UInt64.ofNat i) 7,
   (List.range n.toNat).foldl (fun a i => a + UInt64.ofNat i) 7)

def traced (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun a i => dbgTrace "effect" fun _ => a + UInt64.ofNat i * UInt64.ofNat i) 7

open Lean in
run_cmd do
  let cases : List (Name × Value) := [(``original, .scalar 21), (``shifted, .scalar 43),
    (``shiftedSeven, .scalar 33), (``subtracted, .scalar 3),
    (``paired, .pair (.vector [3,4,7,12]) (.pair (.vector [7,7,6,4,1]) (.scalar 13)))]
  for (name, expected) in cases do
    let some (.defnInfo src) := (← getEnv).find? name | throwError "missing {name}"
    let some plan := LeanNative.Dataflow.extract src.value 4 | throwError "missed {name}"
    unless ResultRel (evalPlan plan) == some expected &&
        evalRecognizedExpr src.value env == some expected do throwError "wrong result for {name}"
  let some (.defnInfo d) := (← getEnv).find? ``traced | throwError "missing loop"
  unless (LeanNative.Dataflow.extract d.value 4).isNone do throwError "accepted effectful step"
  let some (.inductInfo c) := (← getEnv).find? ``IR.LNIR0.Code | throwError "missing Code"
  unless c.ctors.length == 13 do throwError "LNIR0 constructor drift"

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

def reverseSum (n : UInt64) : UInt64 :=
  ((List.range n.toNat).map (fun i => UInt64.ofNat i)).foldl (fun a x => x + a) 7

private def reverseAdd : UserMonoid UInt64 :=
  ⟨⟨fun a b => b + a⟩, 0,
    ⟨fun a b c => (UInt64.add_assoc c b a).symm, fun a => by simp, fun a => by simp⟩⟩

private def reverseLookup (e : Lean.Expr) : Option (UserMonoid UInt64) :=
  match binary? e with
  | some (.u64Add, .bvar 0, .bvar 1) => some reverseAdd
  | _ => none

private theorem reverseLookup_certified : Certified reverseLookup := by
  intro e m h
  unfold reverseLookup at h
  split at h <;> try contradiction
  cases h
  rename_i eq
  rw [callback]
  · simp [eq, callback, reverseAdd]
  all_goals intro he; subst e; contradiction

private def extended : Reducers := ⟨reverseLookup, reverseLookup_certified⟩

private theorem extended_sound : extended.Sound := extended.sound

def tracedMap (n : UInt64) : UInt64 :=
  ((List.range n.toNat).map (fun i => dbgTrace "effect" fun _ => UInt64.ofNat i)).foldl
    (fun a x => a + x) 7

def tracedZip (n : UInt64) : UInt64 :=
  (List.zipWith (fun x y => dbgTrace "effect" fun _ => x + y)
    ((List.range n.toNat).map (fun i => UInt64.ofNat i))
    ((List.range n.toNat).map (fun i => UInt64.ofNat i))).foldl (fun a x => a + x) 7

def tracedFold (n : UInt64) : UInt64 :=
  ((List.range n.toNat).map (fun i => UInt64.ofNat i)).foldl
    (fun a x => dbgTrace "effect" fun _ => a + x) 7

@[instance_reducible] private def wrongAddition : HAdd UInt64 UInt64 UInt64 := ⟨fun x y => x - y⟩

def wrongInstance (n : UInt64) : UInt64 :=
  ((List.range n.toNat).map (fun i => UInt64.ofNat i)).foldl
    (fun a x => @HAdd.hAdd UInt64 UInt64 UInt64 wrongAddition a x) 7

def wrongZip (n : UInt64) : UInt64 :=
  (List.zipWith (fun x y => @HAdd.hAdd UInt64 UInt64 UInt64 wrongAddition x y)
    ((List.range n.toNat).map (fun i => UInt64.ofNat i))
    ((List.range n.toNat).map (fun i => UInt64.ofNat i))).foldl (fun a x => a + x) 7

/-! Adversarial lookups. The public extractor only takes `Reducers`, so each of these must be
impossible to certify. `acceptAll` is the reported exploit: it returns `reverseAdd` for every
callback, including the effectful `tracedFold` step and the noncanonical `wrongInstance` step,
where it would turn the source result `1` into `13`. -/

private def acceptAll : Lean.Expr → Option (UserMonoid UInt64) := fun _ => some reverseAdd

set_option backward.match.sparseCases false in
/-- Ignores the instance argument: matches any `HAdd.hAdd` head. -/
private def acceptAnyAdd (e : Lean.Expr) : Option (UserMonoid UInt64) :=
  match spine e [] with
  | (.const `HAdd.hAdd _, _) => some reverseAdd
  | _ => none

set_option backward.match.sparseCases false in
/-- Canonical syntax, wrong meaning: claims `a - x` is `x + a`. -/
private def subAsAdd (e : Lean.Expr) : Option (UserMonoid UInt64) :=
  match binary? e with
  | some (.u64Sub, .bvar 1, .bvar 0) => some reverseAdd
  | _ => none

/-- The step callbacks of `tracedFold` and `wrongInstance`, as elaborated. -/
private def stepOf (name : Lean.Name) : Lean.MetaM Lean.Expr := do
  let some (.defnInfo d) := (← Lean.getEnv).find? name | throwError "missing {name}"
  let .lam _ _ body _ := d.value | throwError "shape {name}"
  match spine body [] with
  | (.const `List.foldl _, [_, _, .lam _ _ (.lam _ _ rhs _) _, _, _]) => return rhs
  | _ => throwError "shape {name}"

private def canonicalAdd (a x : Lean.Expr) := Lean.mkApp6
  (Lean.mkConst ``HAdd.hAdd [.zero, .zero, .zero])
  (Lean.mkConst ``UInt64) (Lean.mkConst ``UInt64) (Lean.mkConst ``UInt64)
  (Lean.mkApp2 (Lean.mkConst ``instHAdd [.zero]) (Lean.mkConst ``UInt64)
    (Lean.mkConst ``instAddUInt64)) a x

private def tracedStep := Lean.mkApp3 (Lean.mkConst ``dbgTrace [.zero]) (Lean.mkConst ``UInt64)
  (Lean.mkStrLit "effect")
  (Lean.mkLambda `x .default (Lean.mkConst ``Unit) (canonicalAdd (Lean.mkBVar 2) (Lean.mkBVar 1)))

private def wrongStep := Lean.mkApp6 (Lean.mkConst ``HAdd.hAdd [.zero, .zero, .zero])
  (Lean.mkConst ``UInt64) (Lean.mkConst ``UInt64) (Lean.mkConst ``UInt64)
  (Lean.mkConst ``wrongAddition) (Lean.mkBVar 1) (Lean.mkBVar 0)

private def canonicalSub := Lean.mkApp6 (Lean.mkConst ``HSub.hSub [.zero, .zero, .zero])
  (Lean.mkConst ``UInt64) (Lean.mkConst ``UInt64) (Lean.mkConst ``UInt64)
  (Lean.mkApp2 (Lean.mkConst ``instHSub [.zero]) (Lean.mkConst ``UInt64)
    (Lean.mkConst ``instSubUInt64)) (Lean.mkBVar 1) (Lean.mkBVar 0)

example : callback 8 tracedStep = none := rfl
example : callback 8 wrongStep = none := rfl

theorem acceptAll_uncertified : ¬ Certified acceptAll := fun h => by
  have := h tracedStep reverseAdd rfl
  rw [show callback 8 tracedStep = none from rfl] at this
  contradiction

theorem acceptAnyAdd_uncertified : ¬ Certified acceptAnyAdd := fun h => by
  have := h wrongStep reverseAdd rfl
  rw [show callback 8 wrongStep = none from rfl] at this
  contradiction

theorem subAsAdd_uncertified : ¬ Certified subAsAdd := fun h => by
  have := congrFun (congrFun (Option.some.inj ((h canonicalSub reverseAdd rfl).symm.trans
    (show callback 8 canonicalSub = some fun a b => a - b by rfl))) 0) 1
  simp [reverseAdd] at this
  exact absurd this (by decide)

/-! The hand-built steps are exactly the elaborated callbacks, the core gives them no meaning,
and the plan the uncertified `acceptAll` would have produced diverges from the source (13 vs 1). -/

open Lean in
run_cmd Lean.Elab.Command.liftTermElabM do
  for (name, step) in [(``tracedFold, tracedStep), (``wrongInstance, wrongStep)] do
    let rhs ← stepOf name
    unless rhs.eqv step do throwError "step drift in {name}: {rhs}"
    unless (callback 8 rhs).isNone do throwError "core gave {name} a meaning"
    unless (acceptAll rhs).isSome do throwError "acceptAll must accept {name}"
  let forged := DataflowPlan.fusedMapReduce 4 7 .index (.custom reverseAdd.toCustomOp)
  unless wrongInstance 4 == 1 && runFused forged == some 13 &&
      ResultRel (evalPlan forged) == some (.scalar 13) do
    throwError "exploit witness changed"
  for name in [``tracedFold, ``wrongInstance] do
    let some (.defnInfo d) := (← getEnv).find? name | throwError "missing {name}"
    for ext in [noExtensions, extended] do
      unless (LeanNative.Dataflow.extract d.value 4 ext).isNone do throwError "accepted {name}"

/-- Even pointwise agreement with an uncertified lookup is impossible. -/
private theorem rejects_uncertified {lookup : Lean.Expr → Option (UserMonoid UInt64)}
    (bad : ¬ Certified lookup) (ext : Reducers) : ¬ ∀ e, ext.lookup e = lookup e := by
  intro agree
  exact bad ((funext agree) ▸ ext.certified)

/-- No `Reducers` value can expose any of these lookups. -/
theorem no_unsound_reducers (ext : Reducers) :
    ext.lookup ≠ acceptAll ∧ ext.lookup ≠ acceptAnyAdd ∧ ext.lookup ≠ subAsAdd :=
  ⟨fun h => rejects_uncertified acceptAll_uncertified ext (congrFun h),
   fun h => rejects_uncertified acceptAnyAdd_uncertified ext (congrFun h),
   fun h => rejects_uncertified subAsAdd_uncertified ext (congrFun h)⟩

open Lean in
run_cmd do
  for (name, f) in [(``mapped, mapped), (``zipped, zipped), (``product, product),
      (``reverseSum, reverseSum)] do
    let some (.defnInfo d) := (← getEnv).find? name | throwError "missing {name}"
    let ext := if name == ``reverseSum then extended else noExtensions
    for n in ([0,1,4,9] : List UInt64) do
      let some plan := LeanNative.Dataflow.extract d.value n ext | throwError "missed {name}"
      let expected := some (Value.scalar (f n))
      unless runFused plan == some (f n) && ResultRel (evalPlan plan) == expected &&
          evalRecognizedExpr d.value (exprEnv n) == expected do
        throwError "failed fusion of {name} at {n}"
      if name == ``reverseSum then
        unless (LeanNative.Dataflow.extract d.value n).isNone do throwError "unexpected default"
        unless (match plan with | .fusedMapReduce _ _ _ (.custom _) => true | _ => false) do
          throwError "lost user reducer"
  for name in [``tracedMap, ``tracedZip, ``tracedFold, ``wrongInstance, ``wrongZip] do
    let some (.defnInfo d) := (← getEnv).find? name | throwError "missing {name}"
    unless (LeanNative.Dataflow.extract d.value 0 extended).isNone do
      throwError "accepted {name}"

/-- info: 'LeanNative.Dataflow.extract_pipeline_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.extract_pipeline_sound

private def sequentialLoop (op : IR.LNIR0.PrimOp) (entry := [2,4]) : IR.LNIR0.Code :=
  let w := IR.LNIRType.scalar .i64
  .jp 0 [⟨5,"i",w,false⟩, ⟨6,"acc",w,false⟩]
    (.guard (.wordUlt .i64 5 1)
      (.letOp 8 w op [6,5] (.letOp 9 w (.add .i64) [5,3] (.jmp 0 [9,8])))
      (.ret 6)) (.jmp 0 entry)

example : reify (sequentialLoop (.add .i64)) (some (.rangeReduce 3 7 .u64Add)) ≠
    reify (sequentialLoop (.sub .i64)) (some (.rangeReduce 3 7 .u64Sub)) := by
  intro h
  cases h

/-- The order mutant changes only the initial index and carry. -/
example : reify (sequentialLoop (.sub .i64)) none ≠
    sequentialLoop (.sub .i64) [4,2] := by intro h; cases h

#guard runFused (streamFuse (.mapMap 4 7 .square .square .u64Add)) == some 105
#guard runFused (streamFuse (.zipMap 3 7 .index .square .u64Sub .square .u64Add)) == some 11
#guard runFused (streamFuse (.mapMap 0 7 .index .square custom)) == some 7

/-- info: 'LeanNative.Dataflow.Extract.recognize_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.Extract.recognize_sound
/-- info: 'LeanNative.Dataflow.Extract.extract_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.Extract.extract_sound
/-- info: 'LeanNative.Dataflow.Extract.extractExpr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.Extract.extractExpr_sound
/-- info: 'LeanNative.Dataflow.Sequential.reify_unchanged' does not depend on any axioms -/
#guard_msgs in
#print axioms LeanNative.Dataflow.Sequential.reify_unchanged
/-- info: 'LeanNative.Dataflow.streamFuse_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.streamFuse_sound
/-- info: 'LeanNative.Dataflow.runFused_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.runFused_sound

/-- info: 'LeanNative.Dataflow.Extract.callback_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.Extract.callback_sound
/-- info: 'LeanNative.Dataflow.Extract.Reducers.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.Extract.Reducers.sound
/-- info: 'LeanNative.Dataflow.Extract.extractExpr_certified_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanNative.Dataflow.Extract.extractExpr_certified_sound
/-- info: 'LeanNative.Tests.DataflowExtract.no_unsound_reducers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms no_unsound_reducers

end LeanNative.Tests.DataflowExtract
