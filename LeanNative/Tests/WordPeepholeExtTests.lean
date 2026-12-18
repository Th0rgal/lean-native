import Lean.Elab.Command
import LeanNative.Proofs.Passes.WordPeepholePass

namespace LeanNative.Tests.WordPeepholeExtTests

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.WordPeephole
open LeanNative.Proofs.Passes.WordPeepholeRules
open LeanNative.Proofs.Passes.WordPeepholePass
open LeanNative.Proofs.Passes.ModRefines
open LeanNative.Proofs.Passes.ValNorm

private def fires (s : ScalarTy) (inner outer : PrimOp) (c1 c2 : BitVec 64) (expected : Code) : Bool :=
  let ty := LNIRType.scalar s
  let wrap := fun tail =>
    Code.letLit 1 ty (.word s c1) (.letLit 2 ty (.word s c2) (.letOp 3 ty inner [0, 1] tail))
  let d : Decl :=
    { name := "f", params := [], retTy := ty
      body := wrap (.letOp 4 ty outer [3, 2] (.ret 4)) }
  (runDecl d).body.exactEq (wrap expected)

private def widths : List ScalarTy := [.i8, .i16, .i32, .i64, .usize]

#guard widths.all fun s =>
  fires s (.add s) (.sub s) 0xFFFFFFFFFFFFFFFF#64 s.mask64
    (.letOp 4 (.scalar s) .copy [0] (.ret 4))

#guard widths.all fun s =>
  let ty := LNIRType.scalar s
  fires s (.add s) (.add s) s.mask64 2#64
    (.letLit 5 ty (.word s 1#64) (.letOp 4 ty (.add s) [0, 5] (.ret 4)))

#guard widths.all fun s =>
  let ty := LNIRType.scalar s
  fires s (.band s) (.band s) 0xFFFFFFFFFFFFFFAA#64 0x4C#64
    (.letLit 5 ty (.word s 8#64) (.letOp 4 ty (.band s) [0, 5] (.ret 4)))

-- Rebinding the source removes its dependents, and recording a self-reference is unsafe.
example : eraseFact [(3, .addConst .i8 0 1#64), (4, .andMask .i8 0 7#64)] 0 = [] ∧
    factSafeForDst 0 (.addConst .i8 0 1#64) = false ∧
    factSafeForDst 0 (.andMask .i8 0 7#64) = false := by decide

-- The subtraction result is 254, so the mutant x - y → x fails the step predicate.
example : evalPrimOp (.sub .i8) [.word .i8 3#64, .word .i8 5#64] {} = some (.word .i8 254#64) ∧
    ¬ StepSound [(0, .word .i8 3#64), (1, .word .i8 5#64)] {} (.op .copy [0]) (.word .i8 254#64) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨vs, hargs, hval⟩
  cases hargs
  cases hval

-- The intermediate sum wraps to 1; subtracting in the 64-bit container underflows.
example : (ScalarTy.i8.clamp (254#64 + 3#64) - 3#64) ≠ 254#64 ∧
    ScalarTy.i8.clamp (ScalarTy.i8.clamp (254#64 + 3#64) - 3#64) = 254#64 := by decide

-- Substituting addition's wrong constant or unioning the masks changes the result.
example : evalPrimOp (.add .i8) [.word .i8 1#64, .word .i8 1#64] {} ≠
    evalPrimOp (.add .i8) [.word .i8 1#64, .word .i8 253#64] {} := by decide

example : evalPrimOp (.band .i8) [.word .i8 255#64, .word .i8 8#64] {} ≠
    evalPrimOp (.band .i8) [.word .i8 255#64, .word .i8 238#64] {} := by decide

private def badOracle : ExtOracle := fun _ _ h Q => Q (.word .i8 256#64) h

private def oracleDecl : Decl :=
  let ty := LNIRType.scalar .i8
  { name := "f", params := [], retTy := ty,
    body := .call 0 ty "foreign" [] (.letLit 1 ty (.word .i8 1#64)
      (.letOp 2 ty (.add .i8) [0, 1] (.letOp 3 ty (.sub .i8) [2, 1]
        (.cases 3 [.litAlt (.word .i8 0#64) (.ret 3)] none)))) }

private def oracleModule : Module := { moduleName := "oracle", decls := [oracleDecl] }

-- A normalized entry can still fail refinement when a call introduces an unnormalized word.
example : ¬ PassSound badOracle wpAdm (fun _ => True) runModule := by
  intro hp
  obtain ⟨d, hd, _, hr⟩ := (hp oracleModule trivial).2 "f" oracleDecl rfl
  have heq : some (runDecl oracleDecl) = some d := hd
  cases heq
  have hRef : OmniEval (progOf badOracle oracleModule) [] [] {} oracleDecl.body
      (fun _ _ => True) :=
    .callExtern (Qmid := fun v h => v = .word .i8 256#64 ∧ h = {}) rfl rfl ⟨rfl, rfl⟩
      (by
        rintro _ _ ⟨rfl, rfl⟩
        exact .letLit (.letOp (v := .word .i8 1#64) rfl rfl
          (.letOp (v := .word .i8 0#64) rfl rfl (.cases rfl rfl (.ret rfl rfl trivial)))))
  have hAdm : wpAdm "f" [] [] [] {} := by simp [wpAdm, EnvNorm, HeapNorm]
  have hOpt := hr [] [] {} _ hAdm (fun _ _ _ _ _ _ => trivial) hRef
  cases hOpt with
  | callInternal _ hf _ _ _ => cases hf
  | callExtern _ _ hext hk =>
    have h := hk _ _ hext
    cases h with
    | letLit h =>
      cases h with
      | letOp ha hop h =>
        cases ha; cases hop
        cases h with
        | letOp ha hop h =>
          cases ha; cases hop
          cases h with
          | cases hscrut hmatch _ => cases hscrut; cases hmatch

end LeanNative.Tests.WordPeepholeExtTests
