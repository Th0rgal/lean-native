import LeanNative.Backend.CountdownTarget
import LeanNative.Backend.LLVMAst.Eval

/-! Run actual generated blocks through the existing LLVM evaluator. The sentinel slow
body exposes the chosen branch and both incoming arguments. This fixture exercises
routing only. It is not a source correspondence or a native execution certificate. -/
namespace LeanNative.Countdown.ExecutionTests

open LeanNative.Backend.LLVMAst

private def sentinel : LLVMFn := {
  name := "sample"
  params := [{ name := "counter", ty := .ptr 0 }, { name := "seed", ty := .int .i64 }]
  retTy := .int .i64
  blocks := [{
    label := "entry"
    body := [.ptrtoint "addr" 0 (.reg "counter") .i64,
             .sub "marker" .none .i64 (.reg "addr") (.reg "seed")]
    term := .ret (some (.int .i64, .reg "marker"))
  }]
}

private def returns (expr : WordExpr) (ptr seed expected : BitVec 64) : Bool :=
  match generate sentinel true expr with
  | some (fn, none) =>
    execFn { fns := [fn] } fn [.ptr ptr, .bits .i64 seed] 100 ==
      .returned (some (.bits .i64 expected))
  | _ => false

-- Different seeds distinguish a correct zero case from a counter-based initializer.
#guard returns .pred 1 71 71
#guard returns .pred 1 22 22
#guard returns .pred 3 71 0
#guard returns (.add .acc .pred) 5 71 72
#guard returns (.add .acc .pred) 9 10 16
-- Wrap and mask a variable shift by the word width.
#guard returns (.add .acc (.lit 1)) 3 18446744073709551615 0
#guard returns (.shl (.lit 3) .acc) 3 65 6
#guard returns (.shl (.lit 1) .acc) 3 127 9223372036854775808
#guard returns (.sub .pred .acc) 3 1 18446744073709551615
#guard returns (.mul .acc (.lit 3)) 5 7 63
-- Two iterations distinguish the current predecessor from a repeated initial counter.
#guard returns (.xor .acc .pred) 5 8 9
#guard returns (.xor .acc .pred) 7 8 11
-- Heap-entry sentinel observes the unchanged address and accumulator.
#guard returns .pred 4096 71 4025
#guard returns .pred 8192 22 8170

-- A high bit distinguishes logical and arithmetic shifts without executing a huge fold.
private def maximalScalar : Bool := Id.run do
  let some (fn, none) := generate sentinel true .pred | return false
  let entry :: odd :: _ := fn.blocks | return false
  let st : ExecState := { regs := [("counter", .ptr 0xffffffffffffffff)] }
  let .inr tagged := execInstrs {} 10 st entry.body | return false
  let .inr unboxed := execInstrs {} 10 tagged odd.body | return false
  return lookupReg tagged "cd.isOdd" == some (.bits .i1 1) &&
    lookupReg unboxed "cd.n0" == some (.bits .i64 0x7fffffffffffffff)

#guard maximalScalar

end LeanNative.Countdown.ExecutionTests
