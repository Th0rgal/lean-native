import LeanNative.Backend.CountdownMatch

namespace LeanNative.Countdown.Match.Tests
open LeanNative.IR LeanNative.IR.LNIR0

private def word : LNIRType := .scalar .i64

private def fixture (tail : Code) (release : Nat := 1) (unit : Nat := 1) : LNIR0.Decl :=
  { name := "sample"
    params := [{ id := 0, ty := .obj }, { id := 1, ty := word }]
    retTy := word
    recursive := true
    body := .letLit 2 .obj (.imm 0)
      (.call 3 (.scalar .i8) "lean_native_rt_nat_dec_eq" [0, 2]
        (.cases 3 [
          .litAlt (.word .i8 1) (.rcDec 0 1 (.ret 1)),
          .litAlt (.word .i8 0)
            (.letLit 4 .obj (.imm unit)
              (.call 5 .obj "lean_native_rt_nat_sub" [0, 4]
                (.rcDec 0 release
                  (.call 6 word "lean_native_rt_uint64_of_nat" [5] tail))))] none)) }

private def finish (x : VarId) : Code := .call 999 word "sample" [5, x] (.ret 999)

-- Post-inlining operand order with non-monotone SSA ids, copies and dead pure bindings.
private def workload (shift : Nat) : Code :=
  .letOp 7 word (.add .i64) [1, 6]
    (.letLit 8 word (.word .i64 17)
      (.letOp 13 word .copy [7]
        (.letLit 25 word (.word .i64 (BitVec.ofNat 64 shift))
          (.letOp 29 word (.shl .i64) [13, 25]
            (.letLit 16 word (.word .i64 2)
              (.letOp 17 word (.shl .i64) [29, 16]
                (.letOp 10 word (.bxor .i64) [1, 17] (finish 10))))))))

private def expected (s : UInt64) : WordExpr :=
  .xor .acc (.shl (.shl (.add .acc .pred) (.lit s)) (.lit 2))

#guard (recognize (fixture (workload 3))).toOption == some (expected 3)
#guard (recognize (fixture (workload 4))).toOption == some (expected 4)
#guard recognize (fixture (finish 6) 2) matches .error .shape
#guard recognize (fixture (finish 6) 1 2) matches .error .shape
#guard recognize (fixture (finish 5)) matches .error .shape
#guard recognize (fixture (.call 999 word "sample" [1, 5] (.ret 999))) matches .error .shape
#guard recognize (fixture (.call 3 word "sample" [5, 1] (.ret 3))) matches .error .shape
#guard recognize (fixture (.letOp 7 word .copy [8] (finish 7))) matches .error .shape
#guard recognize (fixture (.letOp 2 word .copy [1] (finish 2))) matches .error .shape
#guard recognize { (fixture (finish 1)) with
  params := [{ id := 0, ty := .obj, borrow := true }, { id := 1, ty := word }] }
  matches .error .shape

private def chain (dup : Bool) : Nat → VarId → Code
  | 0, x => finish x
  | n + 1, x =>
    let dst := n + 10
    let k := chain dup n dst
    if dup then .letOp dst word (.add .i64) [x, x] k
    else .letOp dst word .copy [x] k

-- A full binary expression always has odd size. 255 is the largest possible under 256.
#guard recognize (fixture (chain true 7 1)) matches .ok _
#guard recognize (fixture (chain true 8 1)) matches .error .expansion
#guard recognize (fixture (chain true 12 1)) matches .error .expansion
#guard recognize (fixture (chain false 255 1)) matches .ok .acc
#guard recognize (fixture (chain false 256 1)) matches .ok .acc
#guard recognize (fixture (chain false 257 1)) matches .error .instructions

end LeanNative.Countdown.Match.Tests
