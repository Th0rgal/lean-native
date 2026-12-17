import LeanNative.Semantics.Equiv
import LeanNative.Semantics.LCNFEval

namespace LeanNative.Semantics

open LeanNative.IR

abbrev MonoVal := ValTree
abbrev MonoEnv := List (Lean.FVarId × MonoVal)

inductive MonoCode where
  | ret (x : Lean.FVarId)
  | ctor (dst : Lean.FVarId) (tag : Nat) (args : List Lean.FVarId) (k : MonoCode)
  | box (dst x : Lean.FVarId) (s : ScalarTy) (k : MonoCode)
  | unbox (dst x : Lean.FVarId) (s : ScalarTy) (k : MonoCode)

structure MonoDecl where
  name : Lean.Name
  params : List Lean.FVarId
  body : MonoCode

def evalMonoCode (ρ : MonoEnv) : MonoCode → Option MonoVal
  | .ret x => ρ.lookup x
  | .ctor d tag xs k => do
    let vs ← xs.mapM fun x => ρ.lookup x
    evalMonoCode ((d, .node tag vs []) :: ρ) k
  | .box d x s k => do
    let .word t b ← ρ.lookup x | none
    guard (t == s && s.bits ≤ 32)
    evalMonoCode ((d, .imm (s.clamp b).toNat) :: ρ) k
  | .unbox d x s k => do
    let .imm n ← ρ.lookup x | none
    guard (s.bits ≤ 32 && n < 2 ^ s.bits)
    evalMonoCode ((d, .word s (BitVec.ofNat 64 n)) :: ρ) k

def MonoImpureRel (t : MonoVal) (v : Val) (h : Heap) : Prop := denote h v = some t

mutual
def monoEq : (x y : MonoVal) → Decidable (x = y)
  | .node a xs s, .node b ys t => by
    letI := monoListEq xs ys
    simp only [ValTree.node.injEq]; infer_instance
  | .word a x, .word b y => by simp only [ValTree.word.injEq]; infer_instance
  | .imm a, .imm b => by simp only [ValTree.imm.injEq]; infer_instance
  | .unit, .unit => isTrue rfl
  | .word .., .imm .. | .word .., .unit | .word .., .node ..
  | .imm .., .word .. | .imm .., .unit | .imm .., .node ..
  | .unit, .word .. | .unit, .imm .. | .unit, .node ..
  | .node .., .word .. | .node .., .imm .. | .node .., .unit => isFalse (by intro h; cases h)

def monoListEq : (xs ys : List MonoVal) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys => by
    letI := monoEq x y
    letI := monoListEq xs ys
    simp only [List.cons.injEq]; infer_instance
  | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
end

end LeanNative.Semantics
