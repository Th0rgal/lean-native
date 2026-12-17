import LeanNative.GPU.Tile.Syntax

/-!
# `LeanNative.GPU.Tile.Eval` - Target-driven tile instruction evaluator

Both target descriptors drive the same exact-integer tile evaluator: a tile instruction is a
`(target, K, a, b, c)` tuple and the evaluator ignores the target, computing
`C[i, j] + Σ_{t < K} A[i, t] * B[t, j]` over `Int`. Because the evaluator is target-independent,
the Hopper and CDNA3 descriptors compute the same output for the same operands.
-/

namespace LeanNative.GPU.Tile

/-- One tensor-tile instruction: target, reduction depth, and the `s8` operand matrices plus
    the `s32` accumulator matrix. -/
structure TileInstr where
  target : GPUTarget
  K : Nat
  a : IntMat
  b : IntMat
  c : IntMat
  deriving Inhabited

/-- The shape of a tile instruction: the two operand and accumulator dimensions are carried by
    the matrices themselves (`a.rows x b.cols x K`). -/
def TileInstr.m (i : TileInstr) : Nat := i.a.rows

def TileInstr.n (i : TileInstr) : Nat := i.b.cols

/-- The instruction's operands are shape-consistent: `a : m x K`, `b : K x n`, `c : m x n`. -/
def TileInstr.wellFormed (i : TileInstr) : Prop :=
  i.a.rows = i.m ∧ i.a.cols = i.K ∧ i.b.rows = i.K ∧ i.b.cols = i.n ∧
    i.c.rows = i.m ∧ i.c.cols = i.n

/-- The target's descriptor matches the instruction's shape. -/
def TileInstr.descriptorMatches (i : TileInstr) : Bool :=
  let s : TileShape := { m := i.m, n := i.n, k := i.K }
  i.target.descriptorOf.matches s

/-- The Hopper evaluator: `wgmma.mma_async` over the instruction's `s8` operands. -/
def evalWgmmaInstr (i : TileInstr) (r j : Nat) : Int :=
  evalWgmma i.K i.m i.n i.a i.b i.c r j

/-- The CDNA3 evaluator: `v_mfma_i32_16x16x16_i8` over the instruction's `s8` operands. -/
def evalMfmaInstr (i : TileInstr) (r j : Nat) : Int :=
  evalMfma i.K i.m i.n i.a i.b i.c r j

/-- The target-driven tile evaluator: both targets sum the same exact-integer reduction. -/
def evalTileInstr (i : TileInstr) (r j : Nat) : Int :=
  match i.target with
  | .hopper => evalWgmmaInstr i r j
  | .cdna3 => evalMfmaInstr i r j

/-- The evaluator ignores the target: changing the target leaves the output unchanged. -/
theorem evalTileInstr_target_irrel (t1 t2 : GPUTarget) (K : Nat) (a b c : IntMat) (r j : Nat) :
    evalTileInstr { target := t1, K := K, a := a, b := b, c := c } r j =
      evalTileInstr { target := t2, K := K, a := a, b := b, c := c } r j := by
  cases t1 <;> cases t2 <;> rfl

/-- On the Hopper target the evaluator is the `wgmma` evaluator. -/
theorem evalTileInstr_hopper (i : TileInstr) (r j : Nat) :
    evalTileInstr { i with target := .hopper } r j = evalWgmmaInstr { i with target := .hopper } r j := rfl

/-- On the CDNA3 target the evaluator is the `mfma` evaluator. -/
theorem evalTileInstr_cdna3 (i : TileInstr) (r j : Nat) :
    evalTileInstr { i with target := .cdna3 } r j = evalMfmaInstr { i with target := .cdna3 } r j := rfl

/-- A sequence of tile instructions for one target. -/
structure TileProgram where
  target : GPUTarget
  instrs : List TileInstr
  deriving Inhabited

/-- Evaluate a tile program: concatenate each instruction's `m x n` output grid, in order. -/
def evalTileProgram (p : TileProgram) : List Int :=
  p.instrs.foldl (fun acc i =>
    acc ++ ((List.range i.m).flatMap fun r =>
      (List.range i.n).map fun j => evalTileInstr { i with target := p.target } r j)) []

/-- An empty program evaluates to the empty list. -/
theorem evalTileProgram_nil (target : GPUTarget) :
    evalTileProgram { target := target, instrs := [] } = [] := by
  simp [evalTileProgram]

/-- A single-instruction Hopper program yields the `wgmma` outputs in row-major order. -/
theorem evalTileProgram_single_hopper (i : TileInstr) :
    evalTileProgram { target := .hopper, instrs := [i] } =
      (List.range i.m).flatMap fun r =>
        (List.range i.n).map fun j => evalWgmmaInstr { i with target := .hopper } r j := by
  simp [evalTileProgram, evalTileInstr]

end LeanNative.GPU.Tile
