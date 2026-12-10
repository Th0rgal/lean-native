import LeanNative
import LeanNative.Driver.Optimize
import LeanNative.Proofs.Passes.DagLandProofs

/-!
# Wave 3 Sub-Cone Landing + `CtxFact` Producer Suite (`LeanNative.Tests.Wave3SubConeTests`)

`landSubConesWith` lands every maximal straight-line `i64` sub-cone of a body that is not itself
a straight-line cone (join points, guards, `cases`, calls, non-`i64` parameters):
1. Positive sub-cone landing inside `jp`, `guard` and `cases` (including a declaration with an
   `obj` parameter), each agreeing with the original on concrete inputs.
2. `CtxFact` producer rules through `dagRewriteGate` and `landSubConesWith`: `shift_mask_elim`
   (`x << ((y & 63) & 63)` ⟶ `x << (y & 63)`) and `band_lowmask` (`(y & 255) & 255` ⟶ `y & 255`,
   `7 & 255` ⟶ `7`).
3. Negative / mutant checks: a wrong-polarity certificate, an unguarded shift-mask elimination and
   a refused admission (`allowed = false`) leave the code unchanged and land nothing.
4. End-to-end `runOptimizeWith` with a test-only `fakeBench`: a sub-cone inside a recursive loop
   declaration with an `obj` parameter lands when the benchmark gate passes and nothing lands when
   it fails, with `dag_landed_count ≤ dag_proposed_count`; an all-`i64` declaration with a join
   point is proposed, benchmarked and landed through `fastCheckSubCones`.
-/

namespace LeanNative.Tests.Wave3SubCone

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Transform
open LeanNative.Transform.CongruenceDag
open LeanNative.Transform.DagEmbed
open LeanNative.Transform.DagLand
open LeanNative.Backend.FastCheck
open LeanNative.Driver.Optimize

def i64 : LNIRType := .scalar .i64

/-- `((x * y) &&& (x * y)) + 0` over inputs `x`, `y`, binding `d .. d + 4`: lands as one `x * y`. -/
def redCone (x y d : VarId) : Code :=
  .letOp d i64 (.mul .i64) [x, y] <| .letOp (d + 1) i64 (.mul .i64) [x, y] <|
  .letOp (d + 2) i64 (.band .i64) [d, d + 1] <| .letLit (d + 3) i64 (.word .i64 0) <|
  .letOp (d + 4) i64 (.add .i64) [d + 2, d + 3] <| .ret (d + 4)

def evalC (env : List (VarId × UInt64)) (c : Code) : Option (BitVec 64) :=
  evalScalarCodeQuick [] 64 (env.map fun (v, w) => (v, w.toBitVec)) c

def words : List UInt64 := [0, 1, 7, 64, 255, 0xFFFFFFFFFFFFFFFF, 0x9E3779B97F4A7C15, 0xC2B2AE3D27D4EB4F]

/-- `c` and `c'` agree (and evaluate) on every pair of sample words for inputs `x`, `y`. -/
def agrees2 (x y : VarId) (c c' : Code) : Bool :=
  words.all fun a => words.all fun b =>
    let r := evalC [(x, a), (y, b)] c
    r.isSome && r == evalC [(x, a), (y, b)] c'

/-- `c` is a single `x * y` followed by `ret`. -/
def isSingleMul (x y : VarId) : Code → Bool
  | .letOp _ _ (.mul .i64) [a, b] (.ret _) => a == x && b == y
  | _ => false

/-! ## 1. Positive sub-cone landing -/

-- `jp`: the join-point body is a straight-line `i64` sub-cone; the whole body does not embed.
def jpCode : Code := .jp 0 [{ id := 10, ty := i64 }] (redCone 10 1 20) (.jmp 0 [0])

#guard (embed jpCode).isNone
#guard !(landWith produce true jpCode).landed
#guard (landSubConesWith produce true jpCode).landed
#guard (landSubConesWith produce true jpCode).certified
#guard match (landSubConesWith produce true jpCode).code with
  | .jp 0 [p] body (.jmp 0 [0]) => p.id == 10 && isSingleMul 10 1 body && agrees2 10 1 (redCone 10 1 20) body
  | _ => false
#guard (subCones jpCode).length == 1

-- `guard`: the fast branch lands, the reference fallback (`ret x`) is kept.
def guardCode : Code := .guard (.nonZero .i64 0) (redCone 0 1 2) (.ret 0)

#guard (embed guardCode).isNone
#guard (landSubConesWith produce true guardCode).landed
#guard match (landSubConesWith produce true guardCode).code with
  | .guard (.nonZero .i64 0) fast (.ret 0) => isSingleMul 0 1 fast && agrees2 0 1 (redCone 0 1 2) fast
  | _ => false

-- `cases` on an `obj` scrutinee: every alternative and the default land independently.
def casesCode : Code :=
  .cases 0 [.ctorAlt 0 [] [] (redCone 1 2 10), .litAlt (.imm 1) (.ret 1)] (some (redCone 2 1 20))

#guard (landSubConesWith produce true casesCode).landed
#guard (subCones casesCode).length == 2
#guard match (landSubConesWith produce true casesCode).code with
  | .cases 0 [.ctorAlt 0 [] [] b0, .litAlt (.imm 1) (.ret 1)] (some d) =>
    isSingleMul 1 2 b0 && isSingleMul 2 1 d &&
      agrees2 1 2 (redCone 1 2 10) b0 && agrees2 1 2 (redCone 2 1 20) d
  | _ => false

-- A declaration with a non-`i64` (`obj`) parameter and a non-`i64` prefix: the `i64` tail lands.
def objDecl : Decl :=
  { name := "l_objTail"
    params := [{ id := 0, name := "o", ty := .obj }, { id := 1, name := "x", ty := i64 },
      { id := 2, name := "y", ty := i64 }]
    retTy := i64
    body := .rcInc 0 1 <| .rcDec 0 1 <| redCone 1 2 10 }

#guard !wholeScalarDecl objDecl
#guard (fastCheckDeclPair objDecl objDecl).samplesTested == 0
#guard proposalSampled (fastCheckSubCones produce objDecl.body)
#guard (landSubConesWith produce true objDecl.body).landed
#guard match (landSubConesWith produce true objDecl.body).code with
  | .rcInc 0 1 (.rcDec 0 1 tail) => isSingleMul 1 2 tail && agrees2 1 2 (redCone 1 2 10) tail
  | _ => false
#guard match (landDagModule produce [] true { moduleName := "M", decls := [objDecl] }).decls with
  | [d] => !Code.exactEq d.body objDecl.body
  | _ => false
#guard match (landDagModule produce ["l_objTail"] true { moduleName := "M", decls := [objDecl] }).decls with
  | [d] => Code.exactEq d.body objDecl.body
  | _ => false
-- the uncertified proposal (what the benchmark measures) equals the certified landing here
#guard Code.exactEq (proposeSubCones produce objDecl.body) (landSubConesWith produce true objDecl.body).code

/-! ## 2. `CtxFact` producer rules -/

/-- `x << ((y & 63) & 63)`. -/
def shlMaskCode : Code :=
  .letLit 2 i64 (.word .i64 63) <| .letOp 3 i64 (.band .i64) [1, 2] <|
  .letOp 4 i64 (.shl .i64) [0, 3] <| .ret 4

/-- `(y & 255) & 255`. -/
def lowMaskCode : Code :=
  .letLit 2 i64 (.word .i64 255) <| .letOp 3 i64 (.band .i64) [1, 2] <|
  .letOp 4 i64 (.band .i64) [3, 2] <| .ret 4

/-- `7 & 255`. -/
def constMaskCode : Code :=
  .letLit 2 i64 (.word .i64 7) <| .letLit 3 i64 (.word .i64 255) <|
  .letOp 4 i64 (.band .i64) [2, 3] <| .ret 4

def hasShiftMaskElim (steps : List DagStep) : Bool :=
  steps.any fun | .shift_mask_elim .. => true | _ => false

def hasBandLowmask (steps : List DagStep) : Bool :=
  steps.any fun | .band_lowmask .. => true | _ => false

/-- The default producer's target for `c`, accepted by `dagRewriteGate` and different from the root. -/
def gateAccepts (c : Code) : Bool :=
  (embed c).any fun e =>
    let cand := produce e
    cand.tgt != e.root &&
      (dagRewriteGate (e.extend cand.extra) e.ctx .eqExact (maxSteps e)).withFallback e.root cand.steps
        cand.tgt == cand.tgt

def producerSteps (c : Code) : List DagStep := ((embed c).map fun e => (produce e).steps).getD []

-- `shift_mask_elim`: `x << ((y & 63) & 63)` ⟶ `x << (y & 63)` (lowered as `x << y`, LNIR0 masks)
#guard hasShiftMaskElim (producerSteps shlMaskCode)
#guard !hasBandLowmask (producerSteps shlMaskCode)
#guard gateAccepts shlMaskCode
#guard (landWith produce true shlMaskCode).landed
#guard match (landWith produce true shlMaskCode).code with
  | .letOp _ _ (.shl .i64) [0, 1] (.ret _) => true
  | _ => false
#guard agrees2 0 1 shlMaskCode (landWith produce true shlMaskCode).code

-- `band_lowmask`: `(y & 255) & 255` ⟶ `y & 255`
#guard hasBandLowmask (producerSteps lowMaskCode)
#guard gateAccepts lowMaskCode
#guard match (landWith produce true lowMaskCode).code with
  | .letLit _ _ (.word .i64 255) (.letOp _ _ (.band .i64) [1, _] (.ret _)) => true
  | _ => false
#guard agrees2 0 1 lowMaskCode (landWith produce true lowMaskCode).code

-- `band_lowmask`: `7 & 255` ⟶ `7`
#guard hasBandLowmask (producerSteps constMaskCode)
#guard gateAccepts constMaskCode
#guard match (landWith produce true constMaskCode).code with
  | .letLit _ _ (.word .i64 7) (.ret _) => true
  | _ => false
#guard evalC [] (landWith produce true constMaskCode).code == some 7#64

-- the same rules fire on sub-cones inside a `jp` / `guard` body
def ctxJpCode : Code :=
  .jp 0 [{ id := 10, ty := i64 }]
    (.guard (.nonZero .i64 10) lowMaskCode shlMaskCode) (.jmp 0 [0])

#guard (landSubConesWith produce true ctxJpCode).landed
#guard match (landSubConesWith produce true ctxJpCode).code with
  | .jp 0 _ (.guard _ fast fb) (.jmp 0 [0]) =>
    agrees2 0 1 lowMaskCode fast && agrees2 0 1 shlMaskCode fb &&
      !Code.exactEq fast lowMaskCode && !Code.exactEq fb shlMaskCode
  | _ => false

/-! ## 3. Negative / mutant checks -/

/-- `(x ^ y) ^ y` over inputs `0`, `1`. -/
def xorCode : Code := .letOp 2 i64 (.bxor .i64) [0, 1] <| .letOp 3 i64 (.bxor .i64) [2, 1] <| .ret 3

/-- Producer claiming `xor_cancel` at polarity `p` from the root to `x`. -/
def xorProducer (p : Polarity) (e : Embedded) : Candidate :=
  match e.dag.nodes[e.root]? with
  | some ⟨.bxor, s, _⟩ =>
    match e.dag.nodes[s]? with
    | some ⟨.bxor, x, _⟩ => { steps := [.xor_cancel p e.root], tgt := x }
    | _ => { tgt := e.root }
  | _ => { tgt := e.root }

def xorJp : Code := .jp 0 [{ id := 5, ty := i64 }] xorCode (.jmp 0 [0])

-- control: the exact-polarity certificate lands
#guard (landSubConesWith (xorProducer .eqExact) true xorJp).landed
-- wrong polarity: a `refines` certificate cannot justify an `eqExact` landing
#guard !(landSubConesWith (xorProducer .refines) true xorJp).landed
#guard Code.exactEq (landSubConesWith (xorProducer .refines) true xorJp).code xorJp
#guard (embed xorCode).any fun e =>
  !checkDagTrace e.dag e.ctx [.xor_cancel .refines e.root] .eqExact e.root 0

/-- `x << y` (the embedding masks `y & 63`; `y` itself is unbounded). -/
def shlCode : Code := .letOp 2 i64 (.shl .i64) [0, 1] <| .ret 2

/-- Mutant producer dropping the shift mask without a `shiftLt` guard: `x << (y & 63)` ⟶ `x << y`. -/
def unguardedMaskProducer (e : Embedded) : Candidate :=
  match e.dag.nodes[e.root]? with
  | some ⟨.shl, x, m⟩ =>
    match e.dag.nodes[m]? with
    | some ⟨.band, y, _⟩ =>
      { extra := #[⟨.shl, x, y⟩], steps := [.shift_mask_elim e.root e.dag.nodes.size],
        tgt := e.dag.nodes.size }
    | _ => { tgt := e.root }
  | _ => { tgt := e.root }

#guard (embed shlCode).any fun e =>
  let cand := unguardedMaskProducer e
  cand.tgt != e.root &&
    (checkDagStep (e.extend cand.extra) e.ctx #[] (.shift_mask_elim e.root cand.tgt)).isNone
#guard !(landWith unguardedMaskProducer true shlCode).landed
#guard Code.exactEq (landWith unguardedMaskProducer true shlCode).code shlCode
#guard Code.exactEq (landSubConesWith unguardedMaskProducer true (.guard (.constBool true) shlCode (.ret 0))).code
  (.guard (.constBool true) shlCode (.ret 0))
-- the default producer never fires `shift_mask_elim` on an unguarded amount
#guard !hasShiftMaskElim (producerSteps shlCode)
-- `x << (y & 127)`: `y & 127` is not a valid shift amount, the mask is kept
def shl127Code : Code :=
  .letLit 2 i64 (.word .i64 127) <| .letOp 3 i64 (.band .i64) [1, 2] <|
  .letOp 4 i64 (.shl .i64) [0, 3] <| .ret 4
#guard !hasShiftMaskElim (producerSteps shl127Code)
#guard !(landWith produce true shl127Code).landed

-- regression: `band_lowmask` must not fold the embedding's own shift-amount mask (`3 & 63`), or
-- `backMap` cannot lower the shift and the certified `xor_cancel` in `x << 3 ^ k ^ k` is lost
def hotStepJp : Code :=
  .jp 0 [{ id := 9, ty := i64 }]
    (.letLit 2 i64 (.word .i64 3) <| .letOp 3 i64 (.shl .i64) [0, 2] <|
      .letOp 4 i64 (.bxor .i64) [3, 1] <| .letOp 5 i64 (.bxor .i64) [4, 1] <| .ret 5)
    (.jmp 0 [0])
#guard (landSubConesWith produce true hotStepJp).landed
#guard match (landSubConesWith produce true hotStepJp).code with
  | .jp 0 _ (.letLit _ _ (.word .i64 3) (.letOp _ _ (.shl .i64) [0, _] (.ret _))) _ => true
  | _ => false

-- `(y & 255) & 254` is not a low mask: no `band_lowmask`
def notLowMaskCode : Code :=
  .letLit 2 i64 (.word .i64 255) <| .letOp 3 i64 (.band .i64) [1, 2] <|
  .letLit 4 i64 (.word .i64 254) <| .letOp 5 i64 (.band .i64) [3, 4] <| .ret 5
#guard !hasBandLowmask (producerSteps notLowMaskCode)
#guard !(landWith produce true notLowMaskCode).landed

-- refused admission: `allowed = false` leaves every body unchanged and lands nothing
#guard [jpCode, guardCode, casesCode, objDecl.body, ctxJpCode, xorJp].all fun c =>
  Code.exactEq (landSubConesWith produce false c).code c && !(landSubConesWith produce false c).landed
#guard match (landDagModule produce [] false { moduleName := "M", decls := [objDecl] }).decls with
  | [d] => Code.exactEq d.body objDecl.body
  | _ => false

/-- Bogus producer retargeting the root to the first input leaf (`(x * y) ... ⟶ x`), uncertified. -/
def bogusProducer (e : Embedded) : Candidate :=
  match e.dag.nodes.findIdx? (fun n => match n.op with | .var _ => true | _ => false) with
  | some j => { tgt := j }
  | none => { tgt := e.root }

-- the bogus proposal changes the sub-cone, FastCheck refutes it on a sample, and it never lands
#guard !Code.exactEq (proposeSubCones bogusProducer objDecl.body) objDecl.body
#guard let fc := fastCheckSubCones bogusProducer objDecl.body
  !fc.passed && !proposalSampled fc && fc.samplesTested > 0 &&
    fc.counterexample?.any (·.startsWith "subcone_sample_")
#guard !(landSubConesWith bogusProducer true objDecl.body).landed
#guard Code.exactEq (landSubConesWith bogusProducer true objDecl.body).code objDecl.body

-- `subCones` finds the straight-line tail after a `.call`
def callTailCode : Code := .call 5 i64 "l_f" [0] (redCone 0 5 10)
#guard (embed callTailCode).isNone
#guard match subCones callTailCode with
  | [c] => Code.exactEq c (redCone 0 5 10)
  | _ => false
#guard (landSubConesWith produce true callTailCode).landed

/-! ## 4. End-to-end `runOptimizeWith` (fake ingest + test-only `fakeBench`) -/

/-- A recursive loop over an `obj` cursor whose join-point body is a redundant `i64` sub-cone. -/
def loopDecl : Decl :=
  { name := "l_loop"
    params := [{ id := 0, name := "o", ty := .obj }, { id := 1, name := "x", ty := i64 },
      { id := 2, name := "y", ty := i64 }]
    retTy := i64
    recursive := true
    body := .jp 0 [{ id := 10, ty := i64 }] (redCone 10 2 20)
      (.cases 0 [.ctorAlt 0 [] [] (.jmp 0 [1])]
        (some (.call 11 i64 "l_loop" [0, 1, 2] (.jmp 0 [11])))) }

def loopModule : Module := { moduleName := "SubConeFixture", decls := [loopDecl] }

def fakeBench (refNs optNs : Nat) (seen : IO.Ref (List Module)) :
    Module → List (String × String) → String → Nat → IO BenchOutcome := fun m _ _ runs => do
  seen.modify (· ++ [m])
  let aa := (List.range runs).map fun _ => (1000, 1000)
  let ab := (List.range runs).map fun r =>
    { round := r, refNs := refNs, optNs := optNs, workUnitsRef := 7, workUnitsOpt := 7,
      digestRef := 42, digestOpt := 42, errorCount := 0 : BenchSample }
  return (aa, 0, ab)

/-- An all-`i64` signature whose body has a join point: FastCheck cannot sample it as a whole, so its
    proposal is checked on its sub-cones. -/
def i64JpDecl : Decl :=
  { name := "l_i64Jp"
    params := [{ id := 0, name := "x", ty := i64 }, { id := 1, name := "y", ty := i64 }]
    retTy := i64
    body := jpCode }

def i64JpModule : Module := { moduleName := "SubConeFixture", decls := [i64JpDecl] }

#guard wholeScalarDecl i64JpDecl && !wholeSampledDecl [] i64JpDecl
#guard (fastCheckDeclPair i64JpDecl i64JpDecl).samplesTested == 0
#guard proposalSampled (fastCheckSubCones produce i64JpDecl.body)

/-- Two sub-cones in one `obj`-parameter declaration: a redundant `mul` cone and `(x ^ y) ^ y`. -/
def twoConeDecl : Decl :=
  { name := "l_twoCone"
    params := [{ id := 0, name := "o", ty := .obj }, { id := 1, name := "x", ty := i64 },
      { id := 2, name := "y", ty := i64 }]
    retTy := i64
    body := .cases 0 [.ctorAlt 0 [] [] (redCone 1 2 10)]
      (some (.letOp 20 i64 (.bxor .i64) [1, 2] <| .letOp 21 i64 (.bxor .i64) [20, 2] <| .ret 21)) }

def twoConeModule : Module := { moduleName := "SubConeFixture", decls := [twoConeDecl] }

/-- The default producer, with its certificate dropped on `xor` roots only. -/
def partialCertProducer (e : Embedded) : Candidate :=
  match e.dag.nodes[e.root]? with
  | some ⟨.bxor, _, _⟩ => { produce e with steps := [] }
  | _ => produce e

-- the partially certified landing differs from both the ingested body and the benchmarked proposal
#guard !Code.exactEq (landSubConesWith partialCertProducer true twoConeDecl.body).code twoConeDecl.body
#guard !Code.exactEq (landSubConesWith partialCertProducer true twoConeDecl.body).code
  (proposeSubCones partialCertProducer twoConeDecl.body)

def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw <| IO.userError s!"[Wave3SubCone e2e] FAIL {label}"

def subConeE2E : IO Unit := do
  let root ← IO.FS.createTempDir
  try
    let src := (root / "SubConeFixture.lean").toString
    let stem := optimizeSourceStem src
    let ingest : IO (Module × List (String × String) × String) := pure (loopModule, [], "")
    let seen ← IO.mkRef ([] : List Module)

    -- (a) benchmark win: the loop's sub-cone is benchmarked and lands (no Stage-1/2 certificate)
    let outA := root / "a"
    let rA ← runOptimizeWith src outA 11 ingest (fakeBench 1000 500 seen)
    check "win benchmarked the sub-cone proposal" ((← seen.get).any fun m =>
      (m.findDecl? "l_loop").any fun d => !Code.exactEq d.body loopDecl.body)
    check "win gate" (rA.gatePassed && rA.dagProposedCount == 1 && rA.dagLandedCount == 1)
    check "win landed ≤ proposed" (rA.dagLandedCount ≤ rA.dagProposedCount)
    check "win cone" ((rA.cones.find? (·.declName == "l_loop")).any fun c => c.dagProposed && c.dagLanded)
    check "win no whole-cone certificate" (rA.certifiedConeCount == 0 && rA.certCandidateCount == 0)
    let js ← IO.FS.readFile (outA / "certs" / "receipts.json")
    check "win receipt" ((js.splitOn "\"dag_landed_count\":1").length == 2)
    check "win no Stage-1" !(← (outA / s!"{stem}Optimized.lean").pathExists)

    -- (b) benchmark loss: the sub-cone is proposed and benchmarked but nothing lands
    let outB := root / "b"
    seen.set []
    let rB ← runOptimizeWith src outB 11 ingest (fakeBench 1000 1500 seen)
    check "loss benchmarked" (!(← seen.get).isEmpty)
    check "loss gate" (!rB.gatePassed && rB.dagProposedCount == 1)
    check "loss lands nothing" (rB.dagLandedCount == 0 && rB.cones.all (!·.dagLanded))
    check "loss landed ≤ proposed" (rB.dagLandedCount ≤ rB.dagProposedCount)
    let jsB ← IO.FS.readFile (outB / "certs" / "receipts.json")
    check "loss receipt" ((jsB.splitOn "\"dag_landed_count\":0").length == 2)

    -- (c) refused certificate: benchmark wins but the uncertified proposal never lands
    let outC := root / "c"
    let noCert : Embedded → Candidate := fun e => { produce e with steps := [] }
    let rC ← runOptimizeWith src outC 11 ingest (fakeBench 1000 500 seen) noCert
    check "nocert gate" (rC.gatePassed && rC.dagProposedCount == 1)
    check "nocert lands nothing" (rC.dagLandedCount == 0)

    -- (d) `i64`-signature declaration with a join point: proposed, benchmarked and landed
    let outD := root / "d"
    seen.set []
    let ingestD : IO (Module × List (String × String) × String) := pure (i64JpModule, [], "")
    let rD ← runOptimizeWith src outD 11 ingestD (fakeBench 1000 500 seen)
    check "i64 jp benchmarked" ((← seen.get).any fun m =>
      (m.findDecl? "l_i64Jp").any fun d => !Code.exactEq d.body i64JpDecl.body)
    check "i64 jp gate" (rD.gatePassed && rD.dagProposedCount > 0 && rD.dagLandedCount > 0)
    check "i64 jp landed ≤ proposed" (rD.dagLandedCount ≤ rD.dagProposedCount)
    check "i64 jp cone" ((rD.cones.find? (·.declName == "l_i64Jp")).any fun c => c.dagProposed && c.dagLanded)

    -- (e) partial certificate: the certified landing is not the benchmarked body, so nothing lands
    let outE := root / "e"
    let ingestE : IO (Module × List (String × String) × String) := pure (twoConeModule, [], "")
    let rE ← runOptimizeWith src outE 11 ingestE (fakeBench 1000 500 seen) partialCertProducer
    check "partial gate" (rE.gatePassed && rE.dagProposedCount == 1)
    check "partial lands nothing unmeasured" (rE.dagLandedCount == 0 && rE.cones.all (!·.dagLanded))
  finally
    IO.FS.removeDirAll root

#eval subConeE2E

end LeanNative.Tests.Wave3SubCone
