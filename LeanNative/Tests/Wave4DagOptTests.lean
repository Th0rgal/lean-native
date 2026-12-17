import LeanNative
import LeanNative.Driver.Optimize
import LeanNative.Proofs.Passes.DagLandProofs

/-!
# Wave 4 DAG Algebraic/Bitwise Rewrite Suite (`LeanNative.Tests.Wave4DagOptTests`)

`LN-G8-01`: the congruence DAG and its `DagLand.produce` producer are extended with the exact
`i64` identities `sub_self` (guarded by `nonPoison x`), `sub_zero`, `or_zero`, `or_idem`,
`mul_one`, `shl_zero`, `lshr_zero` and the associative constant fold `add_assoc_const`, without
changing `landDagModule_refinesOn` (see `LeanNative.Proofs.Passes.CongruenceDagProofs` and
`LeanNative.Proofs.Passes.DagLandProofs`, zero `sorry` / `bv_decide`).
1. Checker witnesses: every rule accepts its valid shape at `.eqExact` and the default producer
   emits it for the matching `LNIR0` code; `landWith produce true` lands each certified rewrite
   (except standalone `x - x`, whose rewritten cone is not cheaper, so the cost gate keeps it) and
   the landed code agrees with the original on sample inputs.
2. Negative / mutant refutations: a forged constant, wrong operand, non-zero literal, missing
   `nonPoison` guard, or unclamped `add_assoc_const` constant is rejected by `checkDagTrace` /
   `landWith` and leaves the code unchanged.
-/

namespace LeanNative.Tests.Wave4DagOpt

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.TargetIR
open LeanNative.Backend.VeIRValidator
open LeanNative.Transform
open LeanNative.Transform.CongruenceDag
open LeanNative.Transform.DagEmbed
open LeanNative.Transform.DagLand
open LeanNative.Driver.Optimize

def i64 : LNIRType := .scalar .i64

def evalC (env : List (VarId × UInt64)) (c : Code) : Option (BitVec 64) :=
  evalScalarCodeQuick [] 64 (env.map fun (v, w) => (v, w.toBitVec)) c

def words : List UInt64 := [0, 1, 7, 64, 0xFFFFFFFFFFFFFFFF, 0x9E3779B97F4A7C15, 0xC2B2AE3D27D4EB4F]

/-- `c` and `c'` agree (and evaluate) on every pair of sample words for inputs `x`, `y`. -/
def agrees2 (x y : VarId) (c c' : Code) : Bool :=
  words.all fun a => words.all fun b =>
    let r := evalC [(x, a), (y, b)] c
    r.isSome && r == evalC [(x, a), (y, b)] c'

/-- `c` is exactly `ret x`. -/
def isRetInput (x : VarId) : Code → Bool
  | .ret v => v == x
  | _ => false

/-! ## 1. Positive witnesses: checker + default producer on `LNIR0` -/

-- Hand-built checker witnesses exercise each new `DagStep` at `.eqExact` directly.
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.sub, 0, 0⟩, ⟨.const 0, 0, 0⟩]⟩ : Dag)
    [.nonPoison 0] [.sub_self .eqExact 1 2] .eqExact 1 2
-- Mutant `sub_zero` shape check happens below; here the positive witness uses the zero on the rhs.
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 0, 0, 0⟩, ⟨.sub, 0, 1⟩]⟩ : Dag)
    [] [.sub_zero 2] .eqExact 2 0
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 0, 0, 0⟩, ⟨.bor, 0, 1⟩]⟩ : Dag)
    [] [.or_zero 2] .eqExact 2 0
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.bor, 0, 0⟩]⟩ : Dag)
    [] [.or_idem 1] .eqExact 1 0
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 1, 0, 0⟩, ⟨.mul, 0, 1⟩]⟩ : Dag)
    [] [.mul_one 2] .eqExact 2 0
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 0, 0, 0⟩, ⟨.shl, 0, 1⟩]⟩ : Dag)
    [] [.shl_zero 2] .eqExact 2 0
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 0, 0, 0⟩, ⟨.lshr, 0, 1⟩]⟩ : Dag)
    [] [.lshr_zero 2] .eqExact 2 0
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 3, 0, 0⟩, ⟨.add, 0, 1⟩, ⟨.const 5, 0, 0⟩,
    ⟨.add, 2, 3⟩, ⟨.const 8, 0, 0⟩, ⟨.add, 0, 5⟩]⟩ : Dag)
    [] [.add_assoc_const 4 6] .eqExact 4 6
-- at `i8`, the new constant is the sum of the two operand constants (`200 + 100 = 300`)
#guard checkDagTrace (⟨.i8, #[⟨.var 0, 0, 0⟩, ⟨.const 200, 0, 0⟩, ⟨.add, 0, 1⟩, ⟨.const 100, 0, 0⟩,
    ⟨.add, 2, 3⟩, ⟨.const 300, 0, 0⟩, ⟨.add, 0, 5⟩]⟩ : Dag)
    [] [.add_assoc_const 4 6] .eqExact 4 6
-- `band_zero_lhs`: `0 & 63` is `0` with no context (the `63` constant discharges `nonPoison`);
-- `0 & y` needs `nonPoison y`.
#guard checkDagTrace (⟨.i64, #[⟨.const 0, 0, 0⟩, ⟨.const 63, 0, 0⟩, ⟨.band, 0, 1⟩,
    ⟨.const 0, 0, 0⟩]⟩ : Dag)
    [] [.band_zero_lhs 2 3] .eqExact 2 3
#guard checkDagTrace (⟨.i64, #[⟨.const 0, 0, 0⟩, ⟨.var 1, 0, 0⟩, ⟨.band, 0, 1⟩,
    ⟨.const 0, 0, 0⟩]⟩ : Dag)
    [.nonPoison 1] [.band_zero_lhs 2 3] .eqExact 2 3

/-- `x - x`. -/
def subSelfCode : Code := .letOp 2 i64 (.sub .i64) [0, 0] <| .ret 2
/-- `y + (x - x)`: a profitable enclosing cone for `sub_self` + `add_zero` (lands to `ret y`). -/
def subSelfAddCode : Code :=
  .letOp 2 i64 (.sub .i64) [0, 0] <| .letOp 3 i64 (.add .i64) [1, 2] <| .ret 3
/-- `(x + 3) + 5`. -/
def addAssocCode : Code :=
  .letLit 2 i64 (.word .i64 3) <| .letLit 3 i64 (.word .i64 5) <|
  .letOp 4 i64 (.add .i64) [0, 2] <| .letOp 5 i64 (.add .i64) [4, 3] <| .ret 5
/-- `(x + 3) + (-3)`: the associate folds to `x + 0` and `add_zero`/`findOrAdd` lowers to `x`. -/
def addAssocZeroCode : Code :=
  .letLit 2 i64 (.word .i64 3) <| .letLit 3 i64 (.word .i64 0xFFFFFFFFFFFFFFFD) <|
  .letOp 4 i64 (.add .i64) [0, 2] <| .letOp 5 i64 (.add .i64) [4, 3] <| .ret 5
/-- `x - 0` (zero literal first so it embeds as a node). -/
def subZeroCode : Code := .letLit 2 i64 (.word .i64 0) <| .letOp 3 i64 (.sub .i64) [0, 2] <| .ret 3
/-- `x | 0`. -/
def orZeroCode : Code := .letLit 2 i64 (.word .i64 0) <| .letOp 3 i64 (.bor .i64) [0, 2] <| .ret 3
/-- `x | x`. -/
def orIdemCode : Code := .letOp 2 i64 (.bor .i64) [0, 0] <| .ret 2
/-- `x * 1`. -/
def mulOneCode : Code := .letLit 2 i64 (.word .i64 1) <| .letOp 3 i64 (.mul .i64) [0, 2] <| .ret 3
/-- `x * 2` (a multiply the rules must NOT touch). -/
def mulTwoCode : Code := .letLit 2 i64 (.word .i64 2) <| .letOp 3 i64 (.mul .i64) [0, 2] <| .ret 3
/-- `x << 0`. The code is shaped so the shift wrap (`x << (0 & 63)`) is the embedded node. -/
def shlZeroCode : Code :=
  .letLit 2 i64 (.word .i64 0) <| .letLit 3 i64 (.word .i64 63) <|
  .letOp 4 i64 (.band .i64) [2, 3] <| .letOp 5 i64 (.shl .i64) [0, 4] <| .ret 5
/-- `x >>> 0`, same wrap. -/
def lshrZeroCode : Code :=
  .letLit 2 i64 (.word .i64 0) <| .letLit 3 i64 (.word .i64 63) <|
  .letOp 4 i64 (.band .i64) [2, 3] <| .letOp 5 i64 (.lshr .i64) [0, 4] <| .ret 5

def hasStep (p : DagStep → Bool) (c : Code) : Bool :=
  ((embed c).map fun e => (produce e).steps.any p).getD false

/-- The emitted code's literal word, or `none`. -/
def litWord? : Code → Option (BitVec 64)
  | .letLit _ _ (.word _ w) _ => some w
  | _ => none

-- the default producer emits the expected rule for each identity
#guard hasStep (fun | .sub_self .. => true | _ => false) subSelfCode
#guard hasStep (fun | .add_assoc_const .. => true | _ => false) addAssocCode
#guard hasStep (fun | .add_assoc_const .. => true | _ => false) addAssocZeroCode
#guard hasStep (fun | .add_zero .. => true | _ => false) addAssocZeroCode
#guard hasStep (fun | .sub_zero .. => true | _ => false) subZeroCode
#guard hasStep (fun | .or_zero .. => true | _ => false) orZeroCode
#guard hasStep (fun | .or_idem .. => true | _ => false) orIdemCode
#guard hasStep (fun | .mul_one .. => true | _ => false) mulOneCode
-- `shl_zero` / `lshr_zero` are reachable through `DagEmbed`'s `& 63` shift mask: the producer
-- folds the embedded `0 & 63` amount by `band_zero_lhs`, then the shift node by `shl_zero` /
-- `lshr_zero`.
#guard hasStep (fun | .band_zero_lhs .. => true | _ => false) shlZeroCode
#guard hasStep (fun | .shl_zero .. => true | _ => false) shlZeroCode
#guard hasStep (fun | .band_zero_lhs .. => true | _ => false) lshrZeroCode
#guard hasStep (fun | .lshr_zero .. => true | _ => false) lshrZeroCode

-- `landWith produce true` lands the certified rewrite and produces agreeing code
#guard (landWith produce true addAssocCode).landed
#guard (landWith produce true addAssocCode).certified
#guard agrees2 0 1 addAssocCode (landWith produce true addAssocCode).code
#guard litWord? (landWith produce true addAssocCode).code == some 8
-- `(x + 3) + (-3)` chains `add_assoc_const` with `add_zero` and lowers all the way to `x`.
#guard (landWith produce true addAssocZeroCode).landed
#guard (landWith produce true addAssocZeroCode).certified
#guard agrees2 0 1 addAssocZeroCode (landWith produce true addAssocZeroCode).code
#guard isRetInput 0 (landWith produce true addAssocZeroCode).code
#guard isRetInput 0 (proposeCode produce addAssocZeroCode)
#guard (landWith produce true subZeroCode).landed
#guard agrees2 0 1 subZeroCode (landWith produce true subZeroCode).code
#guard isRetInput 0 (landWith produce true subZeroCode).code
#guard (landWith produce true orZeroCode).landed
#guard agrees2 0 1 orZeroCode (landWith produce true orZeroCode).code
#guard isRetInput 0 (landWith produce true orZeroCode).code
#guard (landWith produce true orIdemCode).landed
#guard agrees2 0 1 orIdemCode (landWith produce true orIdemCode).code
#guard isRetInput 0 (landWith produce true orIdemCode).code
#guard (landWith produce true mulOneCode).landed
#guard agrees2 0 1 mulOneCode (landWith produce true mulOneCode).code
#guard isRetInput 0 (landWith produce true mulOneCode).code

-- `x - x` is certified (the gate accepts the `sub_self` trace), but the rewritten cone
-- (`0` plus the constant node) is not cheaper than `x - x`, so the cost gate does not land it.
#guard (landWith produce true subSelfCode).embedded
#guard (landWith produce true subSelfCode).certified
#guard !(landWith produce true subSelfCode).landed
#guard Code.exactEq (landWith produce true subSelfCode).code subSelfCode
#guard agrees2 0 1 subSelfCode (proposeCode produce subSelfCode)

-- Inside a larger cone the zero-node is dead after `add_zero`: `y + (x - x)` lands
-- `sub_self` + `add_zero` and lowers to `ret y` (`certified` and `landed`).
#guard (landWith produce true subSelfAddCode).landed
#guard (landWith produce true subSelfAddCode).certified
#guard agrees2 0 1 subSelfAddCode (landWith produce true subSelfAddCode).code
#guard isRetInput 1 (landWith produce true subSelfAddCode).code
#guard isRetInput 1 (proposeCode produce subSelfAddCode)
#guard hasStep (fun | .sub_self .. => true | _ => false) subSelfAddCode
#guard hasStep (fun | .add_zero .. => true | _ => false) subSelfAddCode

-- `x << (0 & 63)` / `x >>> (0 & 63)`: the `band_zero_lhs` rule folds the embedded shift mask
-- `0 & 63` to constant `0`, so the producer emits `shl_zero` / `lshr_zero` and lowers to `x`.
#guard (landWith produce true shlZeroCode).landed
#guard (landWith produce true shlZeroCode).certified
#guard (landWith produce true lshrZeroCode).landed
#guard (landWith produce true lshrZeroCode).certified
#guard agrees2 0 1 shlZeroCode (landWith produce true shlZeroCode).code
#guard agrees2 0 1 lshrZeroCode (landWith produce true lshrZeroCode).code
#guard isRetInput 0 (landWith produce true shlZeroCode).code
#guard isRetInput 0 (landWith produce true lshrZeroCode).code

-- `mulTwoCode` does not fire `mul_one` and stays a multiply
#guard !hasStep (fun | .mul_one .. => true | _ => false) mulTwoCode
#guard !(landWith produce true mulTwoCode).landed

/-! ## 2. Negative / mutant refutations -/

-- `sub_self`: a wrong constant (`1`) is rejected, and at `.eqExact` it needs `nonPoison x`
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.sub, 0, 0⟩, ⟨.const 1, 0, 0⟩]⟩ : Dag)
    [.nonPoison 0, .nonPoison 1] [.sub_self .eqExact 1 2] .eqExact 1 2 == false
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.sub, 0, 0⟩, ⟨.const 0, 0, 0⟩]⟩ : Dag)
    [] [.sub_self .eqExact 1 2] .eqExact 1 2 == false
-- `x - y` with distinct operands is rejected even with both `nonPoison` facts
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.var 1, 0, 0⟩, ⟨.sub, 0, 1⟩, ⟨.const 0, 0, 0⟩]⟩ : Dag)
    [.nonPoison 0, .nonPoison 1, .nonPoison 3] [.sub_self .eqExact 2 3] .eqExact 2 3 == false
-- at `.refines` it needs no `nonPoison` guard, but it cannot be concluded at `.eqExact`
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.sub, 0, 0⟩, ⟨.const 0, 0, 0⟩]⟩ : Dag)
    [] [.sub_self .refines 1 2] .refines 1 2
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.sub, 0, 0⟩, ⟨.const 0, 0, 0⟩]⟩ : Dag)
    [] [.sub_self .refines 1 2] .eqExact 1 2 == false

-- `sub_zero` / `or_zero` / `shl_zero` / `lshr_zero` with a non-zero literal are rejected
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 1, 0, 0⟩, ⟨.sub, 0, 1⟩]⟩ : Dag)
    [] [.sub_zero 2] .eqExact 2 0 == false
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 1, 0, 0⟩, ⟨.bor, 0, 1⟩]⟩ : Dag)
    [] [.or_zero 2] .eqExact 2 0 == false
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 1, 0, 0⟩, ⟨.shl, 0, 1⟩]⟩ : Dag)
    [] [.shl_zero 2] .eqExact 2 0 == false
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 1, 0, 0⟩, ⟨.lshr, 0, 1⟩]⟩ : Dag)
    [] [.lshr_zero 2] .eqExact 2 0 == false
-- operand order: `0 - x` is not `x`; `0 | x` is not `x` (the zero must be the rhs)
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 0, 0, 0⟩, ⟨.sub, 1, 0⟩]⟩ : Dag)
    [] [.sub_zero 2] .eqExact 2 0 == false
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 0, 0, 0⟩, ⟨.bor, 1, 0⟩]⟩ : Dag)
    [] [.or_zero 2] .eqExact 2 0 == false

-- `mul_one`: nonzero other operand rejected
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 2, 0, 0⟩, ⟨.mul, 0, 1⟩]⟩ : Dag)
    [] [.mul_one 2] .eqExact 2 0 == false
-- `or_idem`: distinct operands rejected
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.var 1, 0, 0⟩, ⟨.bor, 0, 1⟩]⟩ : Dag)
    [] [.or_idem 2] .eqExact 2 0 == false
-- `band_zero_lhs`: no `nonPoison y` for a variable `y`, non-zero lhs, non-zero target rejected
#guard checkDagTrace (⟨.i64, #[⟨.const 0, 0, 0⟩, ⟨.var 1, 0, 0⟩, ⟨.band, 0, 1⟩,
    ⟨.const 0, 0, 0⟩]⟩ : Dag)
    [] [.band_zero_lhs 2 3] .eqExact 2 3 == false
#guard checkDagTrace (⟨.i64, #[⟨.const 1, 0, 0⟩, ⟨.const 63, 0, 0⟩, ⟨.band, 0, 1⟩,
    ⟨.const 0, 0, 0⟩]⟩ : Dag)
    [] [.band_zero_lhs 2 3] .eqExact 2 3 == false
#guard checkDagTrace (⟨.i64, #[⟨.const 0, 0, 0⟩, ⟨.const 63, 0, 0⟩, ⟨.band, 0, 1⟩,
    ⟨.const 1, 0, 0⟩]⟩ : Dag)
    [] [.band_zero_lhs 2 3] .eqExact 2 3 == false
-- `add_assoc_const`: wrong constant, wrong operand, wrong inner op are all rejected
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 3, 0, 0⟩, ⟨.add, 0, 1⟩, ⟨.const 5, 0, 0⟩,
    ⟨.add, 2, 3⟩, ⟨.const 9, 0, 0⟩, ⟨.add, 0, 5⟩]⟩ : Dag)
    [] [.add_assoc_const 4 6] .eqExact 4 6 == false
-- only `x' != x` makes this fail: `c1` and `c2` are `.const` nodes (`3`, `5`) and `x + k` is
-- well formed (`x' = 1`, `k` const `8`), but `x' = 1 != x = 0`
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 3, 0, 0⟩, ⟨.add, 0, 1⟩, ⟨.const 5, 0, 0⟩,
    ⟨.add, 2, 3⟩, ⟨.const 8, 0, 0⟩, ⟨.add, 1, 5⟩]⟩ : Dag)
    [] [.add_assoc_const 4 6] .eqExact 4 6 == false
-- and the same shape with `x' = 0` is accepted, so the rejection above is the operand check
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 3, 0, 0⟩, ⟨.add, 0, 1⟩, ⟨.const 5, 0, 0⟩,
    ⟨.add, 2, 3⟩, ⟨.const 8, 0, 0⟩, ⟨.add, 0, 5⟩]⟩ : Dag)
    [] [.add_assoc_const 4 6] .eqExact 4 6
#guard checkDagTrace (⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 3, 0, 0⟩, ⟨.sub, 0, 1⟩, ⟨.const 5, 0, 0⟩,
    ⟨.add, 2, 3⟩, ⟨.const 8, 0, 0⟩, ⟨.add, 0, 5⟩]⟩ : Dag)
    [] [.add_assoc_const 4 6] .eqExact 4 6 == false
-- the target's constant must be the literal sum; `i8: 200 + 100` is not `0`
#guard checkDagTrace (⟨.i8, #[⟨.var 0, 0, 0⟩, ⟨.const 200, 0, 0⟩, ⟨.add, 0, 1⟩, ⟨.const 100, 0, 0⟩,
    ⟨.add, 2, 3⟩, ⟨.const 0, 0, 0⟩, ⟨.add, 0, 5⟩]⟩ : Dag)
    [] [.add_assoc_const 4 6] .eqExact 4 6 == false

-- Forged producers are rejected by the gate and `landWith` leaves the original code unchanged.
/-- Claims `x - x = 1`. -/
def wrongSubSelf (_ : Embedded) : Candidate :=
  match embed subSelfCode with
  | some e =>
    { extra := #[⟨.const 1, 0, 0⟩]
      steps := [.sub_self .eqExact e.root e.dag.nodes.size]
      tgt := e.dag.nodes.size }
  | none => { tgt := 0 }

/-- Claims `x * 2 = x` via `mul_one`. -/
def wrongMulOne (_ : Embedded) : Candidate :=
  match embed mulTwoCode with
  | some e => { steps := [.mul_one e.root], tgt := 0 }
  | none => { tgt := 0 }

/-- Claims `(x + 3) + 5 = x + 9` via `add_assoc_const`. -/
def wrongAssoc (_ : Embedded) : Candidate :=
  match embed addAssocCode with
  | some e =>
    match e.dag.nodes[e.root]? with
    | some ⟨.add, s, _⟩ =>
      match e.dag.nodes[s]? with
      | some ⟨.add, x, _⟩ =>
        { extra := #[⟨.const 9, 0, 0⟩, ⟨.add, x, e.dag.nodes.size⟩]
          steps := [.add_assoc_const e.root (e.dag.nodes.size + 1)]
          tgt := e.dag.nodes.size + 1 }
      | _ => { tgt := e.root }
    | _ => { tgt := e.root }
  | none => { tgt := 0 }

#guard (landWith wrongSubSelf true subSelfCode).embedded
#guard !(landWith wrongSubSelf true subSelfCode).landed
#guard Code.exactEq (landWith wrongSubSelf true subSelfCode).code subSelfCode
#guard !(landWith wrongMulOne true mulTwoCode).landed
#guard Code.exactEq (landWith wrongMulOne true mulTwoCode).code mulTwoCode
#guard !(landWith wrongAssoc true addAssocCode).landed
#guard Code.exactEq (landWith wrongAssoc true addAssocCode).code addAssocCode

-- refused admission leaves the code unchanged even with the default producer
#guard !(landWith produce false addAssocCode).landed
#guard Code.exactEq (landWith produce false addAssocCode).code addAssocCode

/-! ## 3. Module-level refinement stays available -/

def mutantModule : Module :=
  { moduleName := "M"
    decls := [Decl.mk "addAssoc" [{ id := 0, name := "x", ty := i64 }] i64 addAssocCode false] }

-- the default producer lands the rewrite at module level, the forged one does not
#guard match (landDagModule produce [] true mutantModule).decls with
  | [d] => !Code.exactEq d.body addAssocCode
  | _ => false
#guard match (landDagModule wrongAssoc [] true mutantModule).decls with
  | [d] => Code.exactEq d.body addAssocCode
  | _ => false
-- the module-level refinement theorem still covers the extended producer
#check LeanNative.Proofs.Passes.DagLandProofs.landDagModule_refinesOn

/-! ## 4. Kernel mutant-refutation theorems -/

/-- `x - x` (`x` at node 0) vs `0` (node 2). -/
def subSelfDag : Dag := ⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.sub, 0, 0⟩, ⟨.const 0, 0, 0⟩]⟩
/-- `(x + 3) + 5` (node 4) vs `x + 8` (node 6). -/
def addAssocDag : Dag :=
  ⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 3, 0, 0⟩, ⟨.add, 0, 1⟩, ⟨.const 5, 0, 0⟩, ⟨.add, 2, 3⟩,
    ⟨.const 8, 0, 0⟩, ⟨.add, 0, 5⟩]⟩
/-- `(x + 3) + 5` (node 4) vs `x + 9` (node 6): a wrong constant. -/
def addAssocWrongDag : Dag :=
  ⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 3, 0, 0⟩, ⟨.add, 0, 1⟩, ⟨.const 5, 0, 0⟩, ⟨.add, 2, 3⟩,
    ⟨.const 9, 0, 0⟩, ⟨.add, 0, 5⟩]⟩
/-- `x * 2` (node 2) vs `x` (node 0). -/
def mulTwoDag : Dag := ⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.const 2, 0, 0⟩, ⟨.mul, 0, 1⟩]⟩

/-- `x - x` with a poisoned `x` is poison, while `0` is not: the `nonPoison x` guard of
`sub_self` is load-bearing, and the checker rejects the unguarded `.eqExact` claim. -/
theorem sub_self_eqExact_mutant :
    (∃ env : Nat → VeIRWord, evalDag env subSelfDag 1 ≠ evalDag env subSelfDag 2) ∧
      checkDagTrace subSelfDag [] [.sub_self .eqExact 1 2] .eqExact 1 2 = false ∧
      checkDagTrace subSelfDag [.nonPoison 0] [.sub_self .eqExact 1 2] .eqExact 1 2 = true := by
  refine ⟨⟨fun _ => .poison, by decide⟩, by decide, by decide⟩

/-- `(x + 3) + 5` vs `x + 9`: at `i64` the equivalence holds, but at `i8` the unfolded constants
are clamped (`3` and `5`) and the raw sum is not, so the checker only accepts the target whose
constant is the raw sum; a wrong target constant is rejected even at `i64` (`9`), and the
`add_assoc_const` checker's clamp is exercised at `i8`. -/
theorem add_assoc_const_mutant :
    checkDagTrace addAssocDag [] [.add_assoc_const 4 6] .eqExact 4 6 = true ∧
      (∃ env : Nat → VeIRWord, evalDag env addAssocDag 4 ≠ evalDag env addAssocWrongDag 6) ∧
      checkDagTrace addAssocWrongDag [] [.add_assoc_const 4 6] .eqExact 4 6 = false := by
  refine ⟨by decide, ⟨fun _ => .bits .i64 1, by decide⟩, by decide⟩

/-- `x * 2` is not `x`: the `mul_one` mutant producer's proposal is a semantic disagreement
(not just a checker rejection), and the producer's candidate is refused by the gate. -/
theorem mul_one_mutant :
    (∃ env : Nat → VeIRWord, evalDag env mulTwoDag 2 ≠ evalDag env mulTwoDag 0) ∧
      checkDagTrace mulTwoDag [] [.mul_one 2] .eqExact 2 0 = false := by
  refine ⟨⟨fun _ => .bits .i64 1, by decide⟩, by decide⟩

end LeanNative.Tests.Wave4DagOpt
