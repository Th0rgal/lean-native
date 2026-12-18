/-!
# Allocation and RC stress benchmark (`benchmarks/workloads/AllocRcBench.lean`)

Prints `"<work_units> <error_count> <digest>"`. `error_count` is the number of failed checks:
the final digest against its reference value, the counted work against its closed form, and
the stage invariants listed below. It is `0` on a correct run.

Stages:
1. Flag, UInt64 pair and Cell: each work unit constructs and consumes one small object across a
   noinline producer/consumer boundary.
2. Tree reset/reuse: `bumpTree` maps a uniquely owned tree, so each node can be updated in place.
3. Tree rebuild: the same `bumpTree` runs while the previous tree is still referenced, so every
   node is copied. Both stages compute the same sequence of trees and must agree on the digest,
   and the still-referenced tree must keep its digest across the update.
4. Shared-alias fanout: one tree is referenced from every cell of a list. Each alias is updated
   while shared, the original must still match the digest computed from its heap indices, and it
   is then updated once more after the aliases are gone.
5. Closure map/fold: `mapList` and `foldList` take their function as a value, so each round
   allocates closures with a captured `UInt64` and passes boxed elements through them.

The tree, alias and closure stages apply the same scalar kernel `nodeStep`. `modelSum` and
`modelList` recompute their final digests from heap indices alone, without building a tree or a
list, and `main` compares the two. `countTree` and a counting fold measure the work actually
performed.

Allocation and RC figures are not part of the output. The companion tests count LNIR0 sites,
which are static: a site may run many times or never.
-/

def mixN (acc x : UInt64) : UInt64 :=
  (acc ^^^ (x + 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9

structure Flag where
  tag : UInt32
  val : UInt64

@[noinline] def mkFlag (x : UInt64) : Flag :=
  if x % 2 == 0 then { tag := 1, val := x + 1 } else { tag := 2, val := x + 2 }

@[noinline] def sumFlag (f : Flag) : UInt64 := f.tag.toUInt64 + f.val

def stageFlag (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | k + 1 =>
    let f := mkFlag x
    stageFlag k (x + 1) (mixN acc (sumFlag f))

@[noinline] def mkPair (a b : UInt64) : UInt64 × UInt64 := (a, b)

@[noinline] def sumPair (p : UInt64 × UInt64) : UInt64 := p.1 + p.2

def stagePair (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | k + 1 =>
    let p := mkPair x (x + 0x10001)
    stagePair k (x + 0x10001) (mixN acc (sumPair p))

inductive Cell where
  | mk : UInt64 → UInt64 → Cell

@[noinline] def mkCell (a b : UInt64) : Cell := Cell.mk a b

@[noinline] def sumCell (c : Cell) : UInt64 :=
  match c with
  | .mk a b => a + b

def stageCell (n : Nat) (x acc : UInt64) : UInt64 :=
  match n with
  | 0 => acc
  | k + 1 =>
    let c := mkCell x (x + k.toUInt64)
    stageCell k (x + 0x10001) (mixN acc (sumCell c))

/-! ## Scalar kernel and allocation-free model -/

/-- Update of one stored value with round key `k`. -/
def nodeStep (v k : UInt64) : UInt64 :=
  mixN (mixN v k) (v >>> 29)

/-- Initial value of the tree node at heap index `i` with `d` levels below it. -/
def seedAt (i : UInt64) (d : Nat) : UInt64 := mixN i d.toUInt64

/-- Initial value of list element `j`. -/
def elemAt (j : UInt64) : UInt64 := mixN j 7

/-- `nodeStep` with keys `off + (n - 1)` down to `off`, the order the stage loops use. -/
def iterStep : Nat → UInt64 → UInt64 → UInt64
  | 0, _, v => v
  | n + 1, off, v => iterStep n off (nodeStep v (off + n.toUInt64))

/-- Digest of the depth `d` tree rooted at heap index `i` after `n` updates, from indices only. -/
def modelSum (n : Nat) (off : UInt64) : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | d + 1, i, acc =>
    modelSum n off d (2 * i + 2)
      (mixN (modelSum n off d (2 * i + 1) acc) (iterStep n off (seedAt i d)))

/-- Digest of list elements `j, j + 1, ...` (`len` of them) after `n` updates, from indices only. -/
def modelList (n : Nat) : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | len + 1, j, acc => modelList n len (j + 1) (mixN acc (iterStep n 0 (elemAt j)))

/-! ## Tree rebuild and reset/reuse -/

inductive Tree where
  | leaf : Tree
  | node : Tree → UInt64 → Tree → Tree

def buildTree : Nat → UInt64 → Tree
  | 0, _ => .leaf
  | d + 1, i => .node (buildTree d (2 * i + 1)) (seedAt i d) (buildTree d (2 * i + 2))

/-- Consumes its tree. A uniquely owned node is updated in place, a shared one is copied. -/
def bumpTree (k : UInt64) : Tree → Tree
  | .leaf => .leaf
  | .node l v r => .node (bumpTree k l) (nodeStep v k) (bumpTree k r)

def sumTree : Tree → UInt64 → UInt64
  | .leaf, acc => acc
  | .node l v r, acc => sumTree r (mixN (sumTree l acc) v)

def countTree : Tree → UInt64 → UInt64
  | .leaf, n => n
  | .node l _ r, n => countTree r (countTree l n + 1)

/-- Result of one stage: digest over all rounds, digest of the final structure, counted work
    units and failed invariant checks. -/
structure StageOut where
  digest : UInt64
  last : UInt64
  work : UInt64
  errors : UInt64

/-- Each round consumes the only reference to `t`. -/
def reuseLoop : Nat → Tree → UInt64 → UInt64 → UInt64 → StageOut
  | 0, _, acc, last, work => ⟨acc, last, work, 0⟩
  | r + 1, t, acc, _, work =>
    let t' := bumpTree r.toUInt64 t
    let s := sumTree t' 0
    reuseLoop r t' (mixN acc s) s (countTree t' work)

/-- Each round reads `t` again after updating it, so `t` is shared during the update and must
    still have digest `last` afterwards. -/
def rebuildLoop : Nat → Tree → UInt64 → UInt64 → UInt64 → UInt64 → StageOut
  | 0, _, acc, last, work, errs => ⟨acc, last, work, errs⟩
  | r + 1, t, acc, last, work, errs =>
    let t' := bumpTree r.toUInt64 t
    let kept := sumTree t 0
    let s := sumTree t' 0
    rebuildLoop r t' (mixN acc s) s (countTree t' work) (if kept == last then errs else errs + 1)

def stageReuse (depth rounds : Nat) : StageOut :=
  let t := buildTree depth 0
  reuseLoop rounds t 0 (sumTree t 0) 0

def stageRebuild (depth rounds : Nat) : StageOut :=
  let t := buildTree depth 0
  rebuildLoop rounds t 0 (sumTree t 0) 0 0

/-! ## Shared-alias fanout -/

def fanout (s : Tree) : Nat → List Tree → List Tree
  | 0, acc => acc
  | n + 1, acc => fanout s n (s :: acc)

/-- Updates every alias with its own key. Returns the digest and the counted work. -/
def drain : List Tree → UInt64 → UInt64 → UInt64 → UInt64 × UInt64
  | [], _, acc, work => (acc, work)
  | t :: ts, k, acc, work =>
    let t' := bumpTree k t
    drain ts (k + 1) (mixN acc (sumTree t' 0)) (countTree t' work)

def stageFanout (depth width : Nat) : StageOut :=
  let base := buildTree depth 0
  let (acc, work) := drain (fanout base width []) 0 0 0
  let kept := sumTree base 0
  let own := bumpTree width.toUInt64 base
  let last := sumTree own 0
  ⟨mixN acc last, last, countTree own work, if kept == modelSum 0 0 depth 0 0 then 0 else 1⟩

/-- `stageFanout` digest from indices only. -/
def modelFanout (depth : Nat) : Nat → UInt64 → UInt64 → UInt64
  | 0, k, acc => mixN acc (modelSum 1 k depth 0 0)
  | w + 1, k, acc => modelFanout depth w (k + 1) (mixN acc (modelSum 1 k depth 0 0))

/-! ## Closure map/fold -/

def mapList (f : UInt64 → UInt64) : List UInt64 → List UInt64
  | [] => []
  | x :: xs => f x :: mapList f xs

def foldList (f : UInt64 → UInt64 → UInt64) : List UInt64 → UInt64 → UInt64
  | [], acc => acc
  | x :: xs, acc => foldList f xs (f acc x)

def sumList : List UInt64 → UInt64 → UInt64
  | [], acc => acc
  | x :: xs, acc => sumList xs (mixN acc x)

def buildList : Nat → List UInt64 → List UInt64
  | 0, acc => acc
  | n + 1, acc => buildList n (elemAt n.toUInt64 :: acc)

def closureLoop : Nat → List UInt64 → UInt64 → UInt64 → StageOut
  | 0, xs, acc, work => ⟨acc, sumList xs 0, work, 0⟩
  | r + 1, xs, acc, work =>
    let k := r.toUInt64
    let ys := mapList (fun x => nodeStep x k) xs
    closureLoop r ys (foldList (fun a x => mixN a (x ^^^ k)) ys acc)
      (foldList (fun n _ => n + 1) ys work)

def stageClosure (len rounds : Nat) : StageOut :=
  closureLoop rounds (buildList len []) 0 0

def main : IO Unit := do
  let flagIters : Nat := 500000
  let pairIters : Nat := 500000
  let cellIters : Nat := 500000
  let treeDepth : Nat := 10
  let treeRounds : Nat := 150
  let aliasDepth : Nat := 6
  let aliasWidth : Nat := 2000
  let listLen : Nat := 1000
  let listRounds : Nat := 150
  let a := stageFlag flagIters 1 0
  let b := stagePair pairIters 5 0
  let c := stageCell cellIters 0x9ABCDEF0 0
  let reuse := stageReuse treeDepth treeRounds
  let rebuild := stageRebuild treeDepth treeRounds
  let fan := stageFanout aliasDepth aliasWidth
  let clo := stageClosure listLen listRounds
  let small := mixN (mixN a b) c
  let digest := mixN (mixN (mixN (mixN small reuse.digest) rebuild.digest) fan.digest) clo.digest
  let counted := reuse.work + rebuild.work + fan.work + clo.work
  let expected := 2 * treeRounds * (2 ^ treeDepth - 1) + (aliasWidth + 1) * (2 ^ aliasDepth - 1) +
    listLen * listRounds
  let workUnits := flagIters + pairIters + cellIters + counted.toNat
  let treeModel := modelSum treeRounds 0 treeDepth 0 0
  let checks : List Bool := [
    digest == 16906952894986003405,
    counted.toNat == expected,
    reuse.digest == rebuild.digest,
    reuse.last == treeModel,
    rebuild.last == treeModel,
    fan.digest == modelFanout aliasDepth aliasWidth 0 0,
    clo.last == modelList listRounds listLen 0 0]
  let stageErrors := reuse.errors + rebuild.errors + fan.errors + clo.errors
  let errCount : Nat := (checks.filter (!·)).length + stageErrors.toNat
  IO.println s!"{workUnits} {errCount} {digest}"
