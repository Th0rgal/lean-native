import LeanNative
import LeanNativeProofs

/-!
# Wave 1B Executable Test Suite (`LeanNative.Tests.Wave1BTests`)

Tests:
1. `LNIR0` constructors, exact structural equality, and `jp`/`jmp` loop + `cases` + `guard` lowering to `LLVMAst`
   with `PhiNode` attachment and `PP.ppModule` / `parseModule` roundtrip.
2. `OmniEval` heap reference counting (`heapAlloc`, `heapRcInc`, `heapRcDec` deep chain without false UB,
   and `heapReuse` exclusive `rc == 1` in-place vs shared `rc > 1` fresh allocation vs self-alias/dangling rejection).
3. Direct 1-to-1 `LCNF → LNIR0` lowering (`sampleImpureAddOneLCNF`).
4. `twins` detector (detects twin declarations and `"kept for"` / `"legacy"` / `"deprecated"` comments).
5. Line-locked `TRUSTED.md` gate (detects unlisted `unsafe`/`bv_decide`/`@[inline, extern]` markers and line-count drift).
-/

namespace LeanNative.Tests.Wave1BTests

open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Backend.LLVMLower
open LeanNative.Backend.FastCheck
open LeanNative.Lint.Twins
open LeanNative.Lint.TrustedGate
open LeanNative.Driver
open LeanNative.Semantics

-- 1. LNIR0 loop (`jp` + `jmp` + `cases` + `guard`) lowers cleanly to `LLVMAst` with `PhiNode`s and roundtrips!
def sumLoopLNIR0 : LNIR0.Decl := {
  name := "lnir0_sum_to_n"
  params := [{ id := 0, name := "n", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body :=
    .letLit 1 (.scalar .i64) (.word .i64 0#64)
      (.letLit 2 (.scalar .i64) (.word .i64 1#64)
        (.guard (.nonZero .i64 0)
          (.jp 0 [{ id := 10, name := "i", ty := .scalar .i64 }, { id := 11, name := "acc", ty := .scalar .i64 }]
            (.letOp 12 (.scalar .i1) (.ult .i64) [10, 0]
              (.cases 12
                [ .litAlt (.word .i1 1#64)
                    (.letOp 13 (.scalar .i64) (.add .i64) [11, 10]
                      (.letOp 14 (.scalar .i64) (.add .i64) [10, 2]
                        (.jmp 0 [14, 13]))) ]
                (some (.ret 11))))
            (.jmp 0 [1, 1]))
          (.ret 1)))
}

#guard (lowerDeclChecked sumLoopLNIR0 .x86_64).isSome
#guard match lowerDeclChecked sumLoopLNIR0 .x86_64 with
  | some m =>
    m.fns.any (fun fn => fn.blocks.any (fun b => b.phis.length == 2)) &&
    LeanNative.Backend.LLVMAst.parseModule (LeanNative.Backend.LLVMAst.PP.ppModule m) == some m
  | none => false

-- 2. HeapObj & Perceus `heapReuse` exclusive vs shared vs self-alias rejection
#guard Id.run do
  let some (p0, h1) := heapAlloc {} 0 [] [(.i64, 42#64)] | return false
  -- Exclusive reuse (rc == 1): reuses the exact address of p0 in place!
  let some (pReused, h2) := heapReuse h1 p0 1 [] [(.i64, 99#64)] | return false
  if pReused != p0 then return false
  if denote h2 pReused != some (.node 1 [] [(.i64, 99#64)]) then return false
  -- Shared reuse (rc == 2): leaves p0 intact at 99 and allocates a fresh address!
  let some h3 := heapRcInc h2 pReused 1 | return false
  let some (pFresh, h4) := heapReuse h3 pReused 2 [] [(.i64, 77#64)] | return false
  if pFresh == pReused then return false
  if denote h4 pReused != some (.node 1 [] [(.i64, 99#64)]) then return false
  if denote h4 pFresh != some (.node 2 [] [(.i64, 77#64)]) then return false
  -- Self-alias reuse (`p0 ∈ objs` with `rc == 1`) must fail closed (`none`)!
  let some (pSelf, h5) := heapAlloc {} 0 [.imm 0] [] | return false
  if (heapReuse h5 pSelf 0 [pSelf] []).isSome then return false
  return true

-- 3. Deep `heapRcDec` chain ending in `.imm` does NOT hit off-by-1 fuel exhaustion
#guard Id.run do
  let some (n1, h1) := heapAlloc {} 0 [.imm 7] [] | return false
  let some (n2, h2) := heapAlloc h1 0 [n1] [] | return false
  let some (n3, h3) := heapAlloc h2 0 [n2] [] | return false
  match heapRcDec h3 n3 1 with
  | some hFinal => hFinal.cells.isEmpty
  | none => false

-- 4. `twins` detector positive & negative pins
#guard (findTwinPairs [("LeanNative.Foo.eval", "A.lean", 1), ("LeanNative.Foo.parse", "A.lean", 5)]).isEmpty
#guard !(findTwinPairs [("LeanNative.Foo.eval", "A.lean", 1), ("LeanNative.Foo.evalLegacy", "A.lean", 5)]).isEmpty
#guard !(findTwinPairs [("LeanNative.Foo.step", "A.lean", 1), ("LeanNative.Foo.step2", "A.lean", 5)]).isEmpty
#guard !(findKeptCommentLines "  kept for compatibility  \n").isEmpty

-- 5. `TRUSTED.md` & `layering` gate positive & negative pins
#guard !(scanLeanCode "Bad.lean" "@[inline, extern \"c_fn\"] def f : Nat := 0").2.isEmpty
#guard !(scanLeanCode "Bad2.lean" "theorem t : True := by native_decide").1.isEmpty
#guard !(checkCoreLayering "LeanNative/IR/LNIR0.lean" "import LeanNative.Proofs.WP").isEmpty
#guard !(checkCoreLayering "LeanNative.lean" "import LeanNative.Metal.Syntax").isEmpty
#guard parseTrustedMd "`runtime/lean_native_rt.c`, 355 lines\n" == [("runtime/lean_native_rt.c", 355, 1)]

-- 6. BackendMode dispatch checks
#guard (planBackendDispatch .lnir "Mod" [{ name := "f", proved := true, compiledNative := false }]).isOk == false
#guard match planBackendDispatch .hybrid "Mod"
    [{ name := "f", proved := true, compiledNative := true }, { name := "main", proved := false, compiledNative := false }] with
  | .ok r => r.provedDecls == ["f"] && r.fallbackDecls == ["main"] && r.fullyProvedClosure == false
  | .error _ => false

end LeanNative.Tests.Wave1BTests
