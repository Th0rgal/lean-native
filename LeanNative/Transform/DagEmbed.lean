import LeanNative.IR.LNIR0
import LeanNative.Transform.CongruenceDag

/-!
# Straight-Line `i64` `LNIR0` to `CongruenceDag` Embedding (`LeanNative.Transform.DagEmbed`)

`embed` translates a straight-line `i64` fragment of `LNIR0` into an `i64` `Dag`. The fragment is:
- `letLit dst (.scalar .i64) (.word .i64 c) k`, embedded as `.const c`;
- `letOp dst (.scalar .i64) op [a, b] k` with `op` one of `add`, `sub`, `mul`, `band`, `bor`,
  `bxor`, `shl`, `lshr` at `.i64`. `shl` / `lshr` mask their amount like `evalPrimOp`, so they
  are embedded as `op x (y & 63)`, which never reaches the DAG's overshift poison;
- `ret x`.

Operands that are not let-bound in the fragment become `.var x` leaves and are listed in
`inputs`. Anything else (other ops or types, `cases`, calls, heap code, join points, guards)
returns `none`. Soundness against `OmniEval` is proved in
`LeanNative.Proofs.Passes.DagEmbedProofs`.
-/

namespace LeanNative.Transform.DagEmbed

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.TargetIR
open LeanNative.Transform.CongruenceDag

/-- Nodes emitted so far, the node of each let-bound or already-read variable, and the free inputs. -/
structure EmbedState where
  nodes : Array DagNode := #[]
  binds : List (VarId × Nat) := []
  inputs : List VarId := []

namespace EmbedState

def dag (s : EmbedState) : Dag := ⟨.i64, s.nodes⟩

/-- Append node `n`; its id is the old `s.nodes.size`. -/
def emit (s : EmbedState) (n : DagNode) : EmbedState := { s with nodes := s.nodes.push n }

def bind (s : EmbedState) (x : VarId) (n : Nat) : EmbedState := { s with binds := (x, n) :: s.binds }

/-- Node of variable `x`, adding a `.var x` input leaf on its first free read. -/
def operand (s : EmbedState) (x : VarId) : EmbedState × Nat :=
  match s.binds.lookup x with
  | some n => (s, n)
  | none =>
    ({ (s.emit ⟨.var x, 0, 0⟩).bind x s.nodes.size with inputs := x :: s.inputs }, s.nodes.size)

end EmbedState

/-- The DAG operator of a supported `i64` binary `PrimOp`, and whether its shift amount is masked. -/
def embedOp : PrimOp → Option (DagOp × Bool)
  | .add .i64 => some (.add, false)
  | .sub .i64 => some (.sub, false)
  | .mul .i64 => some (.mul, false)
  | .band .i64 => some (.band, false)
  | .bor .i64 => some (.bor, false)
  | .bxor .i64 => some (.bxor, false)
  | .shl .i64 => some (.shl, true)
  | .lshr .i64 => some (.lshr, true)
  | _ => none

/-- Emit `op a b`, or `op a (b & 63)` when `masked`; returns the result node. -/
def embedBin (s : EmbedState) (op : DagOp) (masked : Bool) (a b : VarId) : EmbedState × Nat :=
  let pa := s.operand a
  let pb := pa.1.operand b
  if masked then
    let s3 := pb.1.emit ⟨.const ScalarTy.i64.shiftMask64, 0, 0⟩
    let s4 := s3.emit ⟨.band, pb.2, pb.1.nodes.size⟩
    (s4.emit ⟨op, pa.2, s3.nodes.size⟩, s4.nodes.size)
  else (pb.1.emit ⟨op, pa.2, pb.2⟩, pb.1.nodes.size)

def embedLit : Lit → Option (BitVec 64)
  | .word .i64 c => some c
  | _ => none

/-- Embed `c` after the nodes of `s`; returns the final state and the node of the returned var. -/
def embedCode (s : EmbedState) : Code → Option (EmbedState × Nat)
  | .letLit dst ty lit k =>
    match ty, embedLit lit with
    | .scalar .i64, some c => embedCode ((s.emit ⟨.const c, 0, 0⟩).bind dst s.nodes.size) k
    | _, _ => none
  | .letOp dst ty op args k =>
    match ty, embedOp op, args with
    | .scalar .i64, some (d, masked), [a, b] =>
      let p := embedBin s d masked a b
      embedCode (p.1.bind dst p.2) k
    | _, _, _ => none
  | .ret x => some (s.operand x)
  | _ => none

/-- An embedded fragment: its `i64` DAG, the node of the returned value, and the free inputs. -/
structure Embedded where
  dag : Dag
  root : Nat
  inputs : List VarId

def embed (c : Code) : Option Embedded :=
  (embedCode {} c).map fun p => ⟨p.1.dag, p.2, p.1.inputs⟩

/-- The embedded DAG extended with producer-proposed nodes (e.g. e-graph rewrite targets). -/
def Embedded.extend (e : Embedded) (extra : Array DagNode) : Dag :=
  ⟨e.dag.width, e.dag.nodes ++ extra⟩

/-- `nonPoison` of every embedded node: discharged by `embed_sound` on agreeing environments. -/
def Embedded.ctx (e : Embedded) : List CtxFact :=
  (List.range e.dag.nodes.size).map .nonPoison

/-- Gate a producer rewrite of the embedded root: `extra` nodes plus a bounded trace to `tgt`. -/
def Embedded.rewrite (e : Embedded) (extra : Array DagNode) (p : Polarity) (maxSteps : Nat)
    (steps : List DagStep) (tgt : Nat) : Nat :=
  (dagRewriteGate (e.extend extra) e.ctx p maxSteps).withFallback e.root steps tgt

end LeanNative.Transform.DagEmbed
