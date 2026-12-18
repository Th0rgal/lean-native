import LeanNative.Proofs.Dataflow.RecurrenceProofs
import LeanNative.Driver.Optimize

namespace LeanNative.Tests.DataflowRecurrence
open LeanNative.Dataflow

/-! ## Linear recurrences -/

private def fibP := solveRec fibRec
private def tribP := solveRec tribRec
#guard checkRec fibRec fibP && checkRec tribRec tribP
-- Window boundaries and larger indices against the recursive definitions and `seqTerm`.
#guard (List.range 26).all fun n => fibP.term n == fibSeq n && fibRec.seqTerm n == fibSeq n
#guard (List.range 22).all fun n => tribP.term n == tribSeq n && tribRec.seqTerm n == tribSeq n
#guard [90, 127, 128, 129, 500].all fun n => fibP.term n == fibRec.seqTerm n
#guard [3, 4, 63, 64, 65, 300].all fun n => tribP.term n == tribRec.seqTerm n
#guard fibP.term 90 == 2880067194370816120
-- Reversed coefficients disagree: the order-three fixture is not symmetric.
private def tribRev : LinRec Int := ⟨[3, -1, 2], [1, 4, -2]⟩
#guard tribRev.seqTerm 3 != tribRec.seqTerm 3
#guard recReject? tribRec (solveRec tribRev) == some .coeffMismatch

-- Rejections: zero order, mismatched window, wrong shape or order, wrong coefficient.
#guard recReject? (⟨[], []⟩ : LinRec Nat) (solveRec ⟨[], []⟩) == some .zeroOrder
#guard recReject? fibRec ⟨0, [], []⟩ == some .zeroOrder
#guard recReject? fibRec ⟨2, companion [1, 1], [1, 1]⟩ == some .windowMismatch
#guard recReject? fibRec ⟨2, companion [1, 1], [0]⟩ == some .windowMismatch
#guard recReject? (⟨[1, 1], [0]⟩ : LinRec Nat) (solveRec ⟨[1, 1], [0]⟩) == some .windowMismatch
#guard recReject? fibRec ⟨3, companion [1, 1, 0], [0, 1, 1]⟩ == some .orderMismatch
#guard recReject? fibRec ⟨2, [[1, 1]], [0, 1]⟩ == some .shapeMismatch
#guard recReject? fibRec ⟨2, [[1, 1], [1, 0, 0]], [0, 1]⟩ == some .shapeMismatch
#guard recReject? fibRec fibCoeffMutant == some .coeffMismatch
#guard recReject? fibRec ⟨2, [[1, 1], [0, 1]], [0, 1]⟩ == some .coeffMismatch
#guard recReject? tribRec ⟨3, companion [2, -1, 4], [1, 4, -2]⟩ == some .coeffMismatch
-- The gate falls back to the unchanged sequential definition.
#guard checkedRec fibRec (some fibCoeffMutant) == none
#guard checkedRec fibRec (some fibP) == some fibP
#guard execRec fibRec (checkedRec fibRec (some fibCoeffMutant)) 40 == fibRec.seqTerm 40
#guard fibCoeffMutant.term 40 != fibRec.seqTerm 40

/-! ## Witness budgets -/

-- The budget is `(L + 1) ^ 2` list cells, exactly the shape of a good proposal.
#guard recBudget fibRec == 9 && recBudget tribRec == 16
#guard recWitnessSize (recBudget fibRec) fibP == 9 && recWitnessSize (recBudget tribRec) tribP == 16
#guard checkedRec tribRec (some tribP) == some tribP
-- Oversize matrices, rows and windows are rejected by the budget, before `checkRec` runs.
private def tallMatrix : RecProposal Nat := ⟨2, List.replicate 20000 [1, 1], [0, 1]⟩
private def wideRow : RecProposal Nat := ⟨2, [[1, 1] ++ List.replicate 20000 0, [1, 0]], [0, 1]⟩
private def longWindow : RecProposal Nat := ⟨2, companion [1, 1], [0, 1] ++ List.replicate 20000 0⟩
private def extraRow : RecProposal Nat := ⟨2, companion [1, 1] ++ [[]], [0, 1]⟩
#guard [tallMatrix, wideRow, longWindow, extraRow].all fun p =>
  recWitnessSize (recBudget fibRec) p == recBudget fibRec + 1 &&
  ((recGate fibRec).evalGate none (some p) (some p)).isNone && checkedRec fibRec (some p) == none
#guard recReject? fibRec tallMatrix == some .shapeMismatch
#guard recReject? fibRec longWindow == some .windowMismatch
-- The capped scan visits at most `budget + 1` rows and entries (operation count, not timing).
#guard cellsCapVisits (recBudget fibRec) (longWindow.window :: longWindow.matrix) == 10
#guard cellsCapVisits (recBudget fibRec) (tallMatrix.window :: tallMatrix.matrix) == 10
#guard cellsCapVisits (recBudget fibRec) (wideRow.window :: wideRow.matrix) == 10
#guard cellsCapVisits (recBudget fibRec) (fibP.window :: fibP.matrix) == 9
-- A small witness cannot vouch for a different, oversize candidate.
#guard (recGate fibRec).withFallback none (some fibP) (some tallMatrix) == none
#guard (recGate fibRec).withAdmission true none (some fibP) (some fibCoeffMutant) == none
-- Wrong order within budget is still rejected by the checker.
#guard checkedRec fibRec (some ⟨2, [[1], [1]], [0, 1]⟩) == none

/-! ## Operation counts -/

private def popcount (k : Nat) : Nat := (Nat.toDigits 2 k).count '1'
-- Exactly `log₂ k` squarings and `popcount k - 1` extra products of `2 L³` operations each.
#guard (List.range 600).all fun k => k == 0 ||
  (binPow 2 (companion [1, 1]) k).2 == matMulOps 2 * (Nat.log2 k + popcount k - 1)
#guard (List.range 600).all fun k => k == 0 ||
  (binPow 3 (companion [2, -1, 3]) k).2 == matMulOps 3 * (Nat.log2 k + popcount k - 1)
#guard (List.range 600).all fun n =>
  (tribP.termOps n).2 ≤ 2 * matMulOps 3 * Nat.log2 n + 2 * 3 ^ 2
#guard (tribP.termOps 2).2 == 0 && (tribP.termOps 3).2 == 18
#guard (fibP.termOps 1000).2 == 264 && fibRec.seqOps 1000 == 3996
#guard (tribP.termOps 100000).2 == 1314 && tribRec.seqOps 100000 == 599988

/-- Deterministic operation counts fed to the production gate: no timing or speedup claim. -/
private def opsGate (p : RecProposal Int) (r : LinRec Int) (n : Nat) :
    Driver.Optimize.BenchGateDecision :=
  let seq := r.seqOps n
  let pow := (p.termOps n).2
  Driver.Optimize.benchmarkGate
    { runs := 11, aaPairCount := 11, abSampleCount := 11, errorCount := 0
      workUnitsMatched := true
      digestsMatched := p.term n == r.seqTerm n
      abGainPermille := if pow < seq then (seq - pow) * 1000 / seq else 0
      aaSpreadPermille := 0 }
#guard (opsGate tribP tribRec 100000).passed
#guard !(opsGate tribP tribRec 20).passed
#guard (opsGate tribP tribRec 20).reason == "ab_gain_permille = 0"
private def gateChoice (n : Nat) :=
  (recGate tribRec).withAdmission (opsGate tribP tribRec n).passed none (some tribP) (some tribP)
#guard gateChoice 100000 == some tribP && gateChoice 20 == none

/-! ## Wavefronts -/

-- Rectangular grids with north and west (and northwest) dependencies; the cell function is not
-- symmetric, so a wrong input order or a stale read changes the result.
private def nw : GridDP Nat := ⟨4, 7, [(1, 0), (0, 1)], 1, fun i j xs => (3 * xs.headD 0 +
  7 * xs.getLastD 0 + i + 2 * j) % 1000003⟩
private def tall : GridDP Nat := ⟨6, 3, [(1, 0), (0, 1), (1, 1)], 2, fun i j xs =>
  (xs.foldl (fun a x => 5 * a + x) (i + 1) + j) % 1000003⟩
private def agree (g : GridDP Nat) (p : WaveProposal) : Bool :=
  (List.range g.rows).all fun i => (List.range g.cols).all fun j => p.run g i j == g.val i j

private def antiPos := solveAntiDiagonal nw
private def antiNeg : WaveProposal := ⟨[[1, 1], [1, 0]], nw.deps⟩
private def steep : WaveProposal := ⟨[[2, 1], [1, 0]], tall.deps⟩
#guard antiPos.det == 1 && antiNeg.det == -1 && steep.det == -1
#guard checkWave nw antiPos && checkWave nw antiNeg && checkWave tall (solveAntiDiagonal tall)
#guard checkWave tall steep && checkWave tall ⟨[[1, 1], [1, 0]], tall.deps⟩
#guard agree nw antiPos && agree nw antiNeg
#guard agree tall (solveAntiDiagonal tall) && agree tall steep
#guard (List.range 4).all fun i => (List.range 7).all fun j =>
  execWave nw (checkedWave nw (some antiNeg)) i j == nw.val i j
-- Anti-diagonals of a 4 × 7 grid: 10 waves of sizes 1, 2, 3, 4, 4, 4, 4, 3, 2, 1.
#guard (antiPos.times 4 7).map (antiPos.waveCells 4 7 · |>.length) == [1, 2, 3, 4, 4, 4, 4, 3, 2, 1]
#guard antiPos.waveCells 4 7 3 == [(3, 0), (2, 1), (1, 2), (0, 3)]
#guard antiPos.runOps 4 7 == (10, 28, 70) && antiNeg.runOps 4 7 == (10, 28, 40)
#guard (solveAntiDiagonal tall).runOps 6 3 == (8, 18, 24) && steep.runOps 6 3 == (13, 18, 78)

-- Rejections: shape, determinant 0 or magnitude 2, missing, backward or same-wave dependency.
#guard (WaveProposal.mk [[1, 1]] nw.deps).reject? nw.deps == some .shape
#guard (WaveProposal.mk [[1, 1, 0], [0, 1, 0]] nw.deps).reject? nw.deps == some .shape
#guard (WaveProposal.mk [[1, 1], [1, 1]] nw.deps).reject? nw.deps == some .notUnimodular
#guard (WaveProposal.mk [[1, 1], [-1, 1]] nw.deps).reject? nw.deps == some .notUnimodular
#guard (WaveProposal.mk [[1, 1], [1, -1]] nw.deps).reject? nw.deps == some .notUnimodular
#guard (WaveProposal.mk [[1, 1], [0, 1]] [(0, 1)]).reject? nw.deps == some (.missingDep (1, 0))
#guard (WaveProposal.mk [[1, 1], [0, 1]] [(1, 0)]).reject? tall.deps == some (.missingDep (0, 1))
#guard (WaveProposal.mk [[1, -1], [0, 1]] nw.deps).reject? nw.deps == some (.backward (0, 1))
#guard (WaveProposal.mk [[0, 1], [1, 0]] nw.deps).reject? nw.deps == some (.sameWave (1, 0))
#guard (WaveProposal.mk [[1, -1], [1, 0]] tall.deps).reject? tall.deps == some (.backward (0, 1))
#guard (WaveProposal.mk [[1, 1], [0, 1]] [(0, 0)]).reject? [(0, 0)] == some (.sameWave (0, 0))
-- A missing north dependence under a unimodular skew where west still advances: rejected and,
-- run unchecked, wrong.
private def dropNorth : WaveProposal := ⟨[[0, 1], [1, 0]], [(0, 1)]⟩
#guard dropNorth.det == -1 && dropNorth.time 0 1 > 0
#guard dropNorth.reject? nw.deps == some (.missingDep (1, 0))
#guard !agree nw dropNorth && !agree nw ⟨[[1, -1], [0, 1]], nw.deps⟩
#guard checkedWave nw (some dropNorth) == none
#guard execWave nw (checkedWave nw (some dropNorth)) 3 6 == nw.val 3 6

/-! ## Wavefront witness budgets -/

-- The budget is the `2 × 2` skew (6 cells) plus the source dependences.
#guard waveBudget nw == 8 && waveBudget tall == 9
#guard waveWitnessSize (waveBudget nw) antiPos == 8 && waveWitnessSize (waveBudget tall) steep == 9
#guard [antiPos, antiNeg].all fun p => checkedWave nw (some p) == some p
#guard checkedWave tall (some steep) == some steep
-- Scheduled dependences in another order are kept.
private def swapped : WaveProposal := ⟨[[1, 1], [0, 1]], [(0, 1), (1, 0)]⟩
#guard checkedWave nw (some swapped) == some swapped
-- Oversize skews (extra rows, long rows) and dependence sets are rejected before `checkWave` runs.
private def manyRows : WaveProposal := ⟨[[1, 1], [0, 1]] ++ List.replicate 20000 [], nw.deps⟩
private def longSkewRow : WaveProposal := ⟨[[1, 1] ++ List.replicate 20000 0, [0, 1]], nw.deps⟩
private def manyDeps : WaveProposal := ⟨[[1, 1], [0, 1]], nw.deps ++ List.replicate 20000 (1, 0)⟩
private def oneExtraDep : WaveProposal := ⟨[[1, 1], [0, 1]], nw.deps ++ [(1, 1)]⟩
#guard [manyRows, longSkewRow, manyDeps, oneExtraDep].all fun p =>
  waveWitnessSize (waveBudget nw) p > waveBudget nw &&
  ((waveGate nw).evalGate none (some p) (some p)).isNone && checkedWave nw (some p) == none
-- `reject?` alone accepts the duplicated and extra advancing dependences: the budget catches them.
#guard manyDeps.reject? nw.deps == none && oneExtraDep.reject? nw.deps == none
#guard manyRows.reject? nw.deps == some .shape && longSkewRow.reject? nw.deps == some .shape
#guard waveWitnessSize (waveBudget nw) manyDeps == 2 * waveBudget nw - 1
#guard [manyRows, longSkewRow].all fun p => cellsCapVisits (waveBudget nw) p.skew == 9
-- A small witness cannot vouch for a different candidate.
#guard (waveGate nw).withFallback none (some antiPos) (some manyDeps) == none
#guard (waveGate nw).withFallback none (some antiPos) (some dropNorth) == none
-- Within budget, the checker still rejects unimodularity and dependence failures.
#guard checkedWave nw (some ⟨[[1, 1], [1, 1]], nw.deps⟩) == none
#guard checkedWave nw (some ⟨[[1, -1], [0, 1]], nw.deps⟩) == none
#guard (List.range 4).all fun i => (List.range 7).all fun j =>
  execWave nw (checkedWave nw (some manyDeps)) i j == nw.val i j

end LeanNative.Tests.DataflowRecurrence
