import LeanNative.Backend.CountdownMatch

namespace LeanNative.Countdown.Match.Tests
open LeanNative.IR LeanNative.IR.LNIR0

private def word : LNIRType := .scalar .i64

private structure Skeleton where
  eqName : String := "lean_native_rt_nat_dec_eq"
  convertName : String := "lean_native_rt_uint64_of_nat"
  zeroTy : LNIRType := .obj
  eqTy : LNIRType := .scalar .i8
  unitTy : LNIRType := .obj
  subTy : LNIRType := .obj
  convertTy : LNIRType := word
  zeroTag : Nat := 0
  scrut : VarId := 3
  result : VarId := 1
  eqArgs : List VarId := [0, 2]
  subArgs : List VarId := [0, 4]
  convertArg : VarId := 5
  released : VarId := 0
  zeroReleases : Nat := 1
  zeroCase : BitVec 64 := 1
  positiveCase : BitVec 64 := 0
  converted : VarId := 6

private def fixture (tail : Code) (release : Nat := 1) (unit : Nat := 1)
    (sub : String := "lean_native_rt_nat_sub") (swap : Bool := false)
    (fallback : Option Code := none) (early : Bool := false)
    (sk : Skeleton := {}) : LNIR0.Decl :=
  let zero : Alt Code := .litAlt (.word .i8 sk.zeroCase) (.rcDec 0 sk.zeroReleases (.ret sk.result))
  let convert := Code.call sk.converted sk.convertTy sk.convertName [sk.convertArg] tail
  let next := if early then Code.rcDec 0 release (.call 5 sk.subTy sub sk.subArgs convert)
              else Code.call 5 sk.subTy sub sk.subArgs (.rcDec sk.released release convert)
  let pos : Alt Code := .litAlt (.word .i8 sk.positiveCase) (.letLit 4 sk.unitTy (.imm unit) next)
  { name := "sample"
    params := [{ id := 0, ty := .obj }, { id := 1, ty := word }]
    retTy := word
    recursive := true
    body := .letLit 2 sk.zeroTy (.imm sk.zeroTag)
      (.call 3 sk.eqTy sk.eqName sk.eqArgs
        (.cases sk.scrut (if swap then [pos, zero] else [zero, pos]) fallback)) }

private def finish (x : VarId) : Code := .call 999 word "sample" [5, x] (.ret 999)

#guard recognize (fixture (finish 1) (early := true)) matches .error .shape
#guard recognize (fixture (finish 1) (swap := true)) matches .error .shape
#guard recognize (fixture (finish 1) (fallback := some (.ret 1))) matches .error .shape
#guard recognize (fixture (finish 1) (sub := "other")) matches .error .shape
#guard recognize { (fixture (finish 1)) with recursive := false } matches .error .shape
#guard recognize (fixture (.letOp 7 word (.udiv .i64) [1, 6] (finish 7))) matches .error .shape

private def rejects (sk : Skeleton) : Bool :=
  recognize (fixture (finish 6) (sk := sk)) matches .error .shape

#guard recognize (fixture (finish 6)) matches .ok .pred
#guard rejects { eqArgs := [2, 0] }
#guard rejects { subArgs := [4, 0] }
#guard rejects { convertArg := 0 }
#guard rejects { released := 5 }
#guard rejects { zeroReleases := 2 }
#guard rejects { zeroCase := 2 }
#guard rejects { positiveCase := 2 }
-- Keep the returned word in scope even when the conversion shadows a scalar.
#guard recognize (fixture (finish 1) (sk := { converted := 1 })) matches .error .shape
#guard rejects { eqName := "other" }
#guard rejects { convertName := "other" }
#guard rejects { zeroTy := word }
#guard rejects { eqTy := word }
#guard rejects { unitTy := word }
#guard rejects { subTy := word }
#guard rejects { convertTy := .obj }
#guard rejects { zeroTag := 1 }
#guard rejects { scrut := 0 }
#guard rejects { result := 0 }
#guard recognize { (fixture (finish 1)) with name := "renamed" } matches .error .shape
#guard (recognize (fixture (.letOp 7 word (.sub .i64) [6, 1] (finish 7)))).toOption ==
  some (.sub .pred .acc)
#guard (recognize (fixture (.letOp 7 word (.mul .i64) [1, 6] (finish 7)))).toOption ==
  some (.mul .acc .pred)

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

-- Isolate the recursive counter check with a valid accumulator.
#guard recognize (fixture (.call 999 word "sample" [0, 1] (.ret 999))) matches .error .shape

private def tree : Nat → WordExpr
  | 0 => .acc
  | n + 1 => .add (tree n) (tree n)

-- Binary trees have odd size. Add one leaf to 255 nodes to reach 257.
#guard (recognize (fixture (chain true 7 1))).toOption == some (tree 7)
private def tooLarge : Code :=
  let rec go : Nat → VarId → Code
    | 0, x => .letOp 42 word (.add .i64) [x, 1] (finish 42)
    | n + 1, x => .letOp (10+n) word (.add .i64) [x, x] (go n (10+n))
  go 7 1
#guard recognize (fixture tooLarge) matches .error .expansion
#guard recognize (fixture (chain true 8 1)) matches .error .expansion
#guard recognize (fixture (chain true 12 1)) matches .error .expansion
-- The fixed skeleton binds 4 scalars. Instruction exhaustion takes precedence.
#guard recognize (fixture (chain false 251 1)) matches .ok .acc
#guard recognize (fixture (chain false 252 1)) matches .ok .acc
#guard recognize (fixture (chain false 253 1)) matches .error .bindings
#guard recognize (fixture (chain false 255 1)) matches .error .bindings
#guard recognize (fixture (chain false 256 1)) matches .error .bindings
#guard recognize (fixture (chain false 257 1)) matches .error .instructions

-- Post-inlining HotPoly declaration from 19365599. Vary all local ids and the
-- recursive symbol consistently to ensure recognition is independent of names.
private def captured (sym : String) (offset : Nat) : LNIR0.Decl :=
  let v := fun i => offset + i
  { name := sym
    params := [{ id := v 0, name := "x.1", ty := .obj }, { id := v 1, name := "x.2", ty := word }]
    retTy := word
    recursive := true
    body := .letLit (v 2) .obj (.imm 0)
      (.call (v 3) (.scalar .i8) "lean_native_rt_nat_dec_eq" [v 0, v 2]
        (.cases (v 3) [
          .litAlt (.word .i8 1) (.rcDec (v 0) 1 (.ret (v 1))),
          .litAlt (.word .i8 0)
            (.letLit (v 4) .obj (.imm 1)
              (.call (v 5) .obj "lean_native_rt_nat_sub" [v 0, v 4]
                (.rcDec (v 0) 1
                  (.call (v 6) word "lean_native_rt_uint64_of_nat" [v 5] <|
                    .letOp (v 7) word (.add .i64) [v 1, v 6] <|
                    .letLit (v 8) word (.word .i64 0x9e3779b97f4a7c15) <|
                    .letOp (v 13) word .copy [v 7] <|
                    .letOp (v 14) word .copy [v 8] <|
                    .letOp (v 19) word .copy [v 13] <|
                    .letOp (v 20) word .copy [v 14] <|
                    .letLit (v 25) word (.word .i64 3) <|
                    .letOp (v 29) word (.shl .i64) [v 19, v 25] <|
                    .letOp (v 15) word .copy [v 29] <|
                    .letLit (v 16) word (.word .i64 2) <|
                    .letOp (v 17) word (.shl .i64) [v 15, v 16] <|
                    .letOp (v 9) word .copy [v 17] <|
                    .letOp (v 10) word (.bxor .i64) [v 1, v 9] <|
                    .call (v 11) word sym [v 5, v 10] (.ret (v 11))))))] none)) }

#guard (recognize (captured "l_runLoop" 0)).toOption == some (expected 3)
#guard (recognize (captured "other" 200)).toOption == some (expected 3)

#guard recognize (captured "lean_native_rt_uint64_of_nat" 0) matches .error .shape

end LeanNative.Countdown.Match.Tests
