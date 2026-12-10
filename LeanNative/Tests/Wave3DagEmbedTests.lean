import LeanNative.Transform.DagEmbed
import LeanNative.Proofs.Passes.DagEmbedProofs

/-!
# Wave 3 `LNIR0` to `CongruenceDag` Embedding Regression Suite (`LeanNative.Tests.Wave3DagEmbedTests`)

Compile-time `#guard` checks:
1. The xxh64 round fragment (`mul`, `add`, `shl`, `lshr`, `bor`) embeds, and its DAG root evaluates
   to the reference round on concrete words.
2. A gate-checked rewrite of the root (`add_zero` + `mul` congruence) is accepted.
3. Mutants: a wrong `rotl` amount is rejected by the gate, `sub` / `bxor` / `band` embed and agree
   with `BitVec`, and unsupported constructs make `embed` return `none`.
4. The DAG's LLVM shifts are poison on overshift (`evalShl` / `evalLshr` at amount `64`).
5. A type annotation that disagrees with the op or literal width is rejected (`letOp`, `letLit`).
6. Gate-accepted congruence steps through `lshr`, `bor` and `sub`, and a wrong `sub` operand order
   is rejected.
7. `.cong .refines` through `lshr` is accepted, which depends on `DagOp.isPoisonMonotone .lshr`
   (mutant M23 `isPoisonMonotone .lshr := false` fails these guards).
-/

namespace LeanNative.Tests.Wave3DagEmbedTests

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Backend.TargetIR
open LeanNative.Backend.VeIRValidator
open LeanNative.Transform.CongruenceDag
open LeanNative.Transform.DagEmbed
open LeanNative.Proofs.Passes.DagEmbedProofs

def denv (a b : BitVec 64) : Nat → VeIRWord := fun i => if i = 0 then .bits .i64 a else .bits .i64 b

def refRound (acc input : BitVec 64) : BitVec 64 :=
  let x := acc + input * xxhPrime2
  ((x <<< 31) ||| (x >>> 33)) * xxhPrime1

def rootValue (c : Code) (a b : BitVec 64) : Option VeIRWord :=
  (embed c).map fun e => evalDag (denv a b) e.dag e.root

#guard (embed xxhRoundCode).isSome
#guard rootValue xxhRoundCode 0x0123456789ABCDEF#64 0xFEDCBA9876543210#64 =
  some (.bits .i64 (refRound 0x0123456789ABCDEF#64 0xFEDCBA9876543210#64))
#guard rootValue xxhRoundCode 0#64 0xFFFFFFFFFFFFFFFF#64 =
  some (.bits .i64 (refRound 0#64 0xFFFFFFFFFFFFFFFF#64))

#guard (embed xxhRoundCode).map (fun e => e.rewrite xxhExtra .eqExact 8 xxhTrace 18) = some 18
#guard (embed xxhRoundCode).map (fun e => e.rewrite xxhExtra .eqExact 4 xxhTrace 18) = some 17
#guard (embed xxhRoundCode).map (fun e => e.rewrite #[⟨.add, 13, 14⟩] .eqExact 8 xxhTrace 18) = some 17

def subXorAnd : Code :=
  .letOp 2 (.scalar .i64) (.sub .i64) [0, 1] <|
  .letOp 3 (.scalar .i64) (.bxor .i64) [2, 0] <|
  .letOp 4 (.scalar .i64) (.band .i64) [3, 1] <|
  .letLit 5 (.scalar .i64) (.word .i64 70#64) <|
  .letOp 6 (.scalar .i64) (.shl .i64) [4, 5] <|
  .ret 6

#guard rootValue subXorAnd 5#64 9#64 = some (.bits .i64 ((((5#64 - 9#64) ^^^ 5#64) &&& 9#64) <<< 6))

#guard (embed (.ret 7)).map (fun e => (e.dag.nodes.size, e.root, e.inputs)) = some (1, 0, [7])
#guard (embed (.letOp 2 (.scalar .i64) (.udiv .i64) [0, 1] (.ret 2))).isNone
#guard (embed (.letOp 2 (.scalar .i64) (.ashr .i64) [0, 1] (.ret 2))).isNone
#guard (embed (.letOp 2 (.scalar .i64) (.add .i64) [0] (.ret 2))).isNone
#guard (embed (.letOp 2 (.scalar .i32) (.add .i32) [0, 1] (.ret 2))).isNone
#guard (embed (.letLit 2 (.scalar .i64) (.word .i32 1#64) (.ret 2))).isNone
#guard (embed (.letLit 2 (.scalar .i64) (.imm 1) (.ret 2))).isNone
#guard (embed (.call 2 (.scalar .i64) "f" [0] (.ret 2))).isNone
#guard (embed (.cases 0 [] (some (.ret 0)))).isNone
#guard (embed .unreachable).isNone

#guard evalLshr .i64 (.bits .i64 1#64) (.bits .i64 64#64) = .poison
#guard evalLshr .i64 (.bits .i64 256#64) (.bits .i64 4#64) = .bits .i64 16#64
#guard evalShl .i64 (.bits .i64 1#64) (.bits .i64 64#64) = .poison
#guard evalShl .i64 (.bits .i64 1#64) (.bits .i64 63#64) = .bits .i64 0x8000000000000000#64

#guard (embed (.letOp 2 (.scalar .i32) (.add .i64) [0, 1] (.ret 2))).isNone
#guard (embed (.letOp 2 (.scalar .i64) (.add .i32) [0, 1] (.ret 2))).isNone
#guard (embed (.letLit 2 (.scalar .i32) (.word .i64 1#64) (.ret 2))).isNone
#guard (embed (.letLit 2 (.scalar .i32) (.word .i32 1#64) (.ret 2))).isNone

/-- Re-derived `lshr` (18), `bor` (19) and round `mul` (20) over the xxh64 round's nodes. -/
def lshrBorExtra : Array DagNode := #[⟨.lshr, 4, 11⟩, ⟨.bor, 8, 18⟩, ⟨.mul, 19, 14⟩]

def lshrBorTrace : List DagStep :=
  [.refl 4, .refl 11, .cong .eqExact 12 18 0 1, .refl 8, .cong .eqExact 13 19 3 2, .refl 14,
    .cong .eqExact 15 20 4 5, .add_zero 17, .trans 7 6]

#guard (embed xxhRoundCode).map (fun e => e.rewrite lshrBorExtra .eqExact 9 lshrBorTrace 20) = some 20
#guard (embed xxhRoundCode).map (fun e => e.rewrite #[⟨.lshr, 4, 7⟩, ⟨.bor, 8, 18⟩, ⟨.mul, 19, 14⟩]
  .eqExact 9 lshrBorTrace 20) = some 17

/-- `lshrBorTrace` at `.refines` polarity: the `lshr` congruence (12 ⊑ 18) is accepted only because
    `DagOp.isPoisonMonotone .lshr = true` (kills mutant M23 `isPoisonMonotone .lshr := false`). -/
def lshrBorRefinesTrace : List DagStep :=
  [.refl 4, .refl 11, .cong .refines 12 18 0 1, .refl 8, .cong .refines 13 19 3 2, .refl 14,
    .cong .refines 15 20 4 5, .add_zero 17, .trans 7 6]

#guard (embed xxhRoundCode).map (fun e => e.rewrite lshrBorExtra .refines 9 lshrBorRefinesTrace 20) = some 20
#guard (embed xxhRoundCode).map (fun e => e.rewrite lshrBorExtra .eqExact 9 lshrBorRefinesTrace 20) = some 17

/-- Single-step M23 witness: a `.refines` congruence through `lshr` with an empty context. -/
def lshrOnlyDag : Dag := ⟨.i64, #[⟨.var 0, 0, 0⟩, ⟨.var 1, 0, 0⟩, ⟨.lshr, 0, 1⟩, ⟨.lshr, 0, 1⟩]⟩

#guard DagOp.isPoisonMonotone .lshr
#guard checkDagTrace lshrOnlyDag [] [.refl 0, .refl 1, .cong .refines 2 3 0 1] .refines 2 3
#guard !checkDagTrace lshrOnlyDag [] [.refl 0, .refl 1, .cong .refines 2 3 0 1] .eqExact 2 3

def subCode : Code := .letOp 2 (.scalar .i64) (.sub .i64) [0, 1] (.ret 2)

#guard (embed subCode).map (fun e => e.rewrite #[⟨.sub, 0, 1⟩] .eqExact 3
  [.refl 0, .refl 1, .cong .eqExact 2 3 0 1] 3) = some 3
#guard (embed subCode).map (fun e => e.rewrite #[⟨.sub, 1, 0⟩] .eqExact 3
  [.refl 0, .refl 1, .cong .eqExact 2 3 0 1] 3) = some 2

end LeanNative.Tests.Wave3DagEmbedTests
