import LeanNative.Backend.LLVMAst.PP

/-!
# `LLVMAst.PP.ppModule` benchmark fixture (`LN-G8-02`)

A deterministic 5,000-function `LLVMModule` fixture (a few globals, one extern declaration,
three basic blocks per function: phi, alloca, store, load, icmp, arithmetic, call, gep, branch)
plus two printers and a CLI:

* `ppModuleUnfusedRef` is the original `String.intercalate`-based reference printer written
  inline. It is deliberately NOT `PP.ppModule`: the `@[csimp]` theorem
  `ppModule_eq_fast : PP.ppModule = ppModuleFast` only rewrites references to `PP.ppModule`,
  so keeping the reference body separate makes the comparison two-sided. The generated C
  for this function calls `l_String_intercalate` and never `ppModuleFast`.
* `ppModuleFusedOpt` is `PP.ppModule`, which `@[csimp] ppModule_eq_fast` rewrites to the
  accumulator-fused `ppModuleFast` at compile time. The generated C for it calls
  `...LeanNative_Backend_LLVMAst_ppModuleFast`, not `...LeanNative_Backend_LLVMAst_PP_ppModule`.
* `main (args : List String)`: `PPModuleBench ref` or `PPModuleBench opt`. It renders the fixture
  `rounds` (50) times, folds every output byte into a 64-bit FNV-1a accumulator (with a
  deterministic mix of the round index), and prints `1 0 <digest_u64>`: `work_units = 1`,
  `error_count = 0`, matching `registry/workloads/WL-COMPILER-PPMODULE.json`.

Both printers must produce the same digest; `benchmarks/run_pp_fusion_bench.py` checks this and
builds the single-entry `RefEntry.lean` / `OptEntry.lean` wrappers used for the A/A + A/B
timing protocol from the marked blocks below (keep the `ppbench:*` comment markers intact).
-/

namespace PPModuleBench

open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst

-- ppbench:shared:begin
/-- Widths are encoded in names so every function's text is distinct. -/
private def widthTag : IntWidth → String
  | .i1 => "1" | .i8 => "8" | .i16 => "16" | .i32 => "32" | .i64 => "64"
  | .i128 => "128" | .i256 => "256" | .i512 => "512"

/-- One deterministic function: three blocks, a phi, arithmetic, memory, a call, a branch. -/
private def mkFn (i : Nat) : LLVMFn :=
  let w : IntWidth := if i % 3 == 0 then .i32 else .i64
  let c (n : Nat) : Operand := .constInt w (BitVec.ofNat w.bits n)
  { name := s!"fn_{toString i}_{widthTag w}"
    retTy := .int w
    params :=
      [ { name := s!"a{i}", ty := .int w, attrs := [.zeroext] }
      , { name := s!"b{i}", ty := .int w }
      , { name := s!"p{i}", ty := .ptr 0 } ]
    blocks :=
      [ { label := s!"entry_{i}"
          phis :=
            [ { dst := s!"idx{i}", ty := .int w
                incomings := [(c 0, s!"entry_{i}"), (.reg s!"idx_next{i}", s!"body_{i}")] } ]
          body :=
            [ .alloca s!"slot{i}" (.int w) 8
            , .store false (.int w) (.reg s!"a{i}") (.reg s!"slot{i}") 8
            , .load s!"ld{i}" false (.int w) (.reg s!"slot{i}") 8
            , .icmp s!"lt{i}" .ult (.int w) (.reg s!"idx{i}") (.reg s!"b{i}")
            , .add s!"sum{i}" .nsw w (.reg s!"ld{i}") (.reg s!"idx{i}")
            , .mul s!"prod{i}" .nuw w (.reg s!"sum{i}") (c (i + 1))
            ]
          term := .condBr (.reg s!"lt{i}") s!"body_{i}" s!"exit_{i}" }
      , { label := s!"body_{i}"
          body :=
            [ .xor s!"mix{i}" w (.reg s!"prod{i}") (c (i * 7 + 3))
            , .add s!"idx_next{i}" .none w (.reg s!"idx{i}") (c 1)
            , .call (some s!"r{i}") (.int w) "helper_double"
                [(.int w, .reg s!"mix{i}"), (.ptr 0, .reg s!"p{i}")]
                .ccc (some .zeroext) [some .zeroext, none]
            , .getelementptr s!"gep{i}" true (.int w) (.reg s!"p{i}")
                [(.i64, .reg s!"idx{i}"), (.i64, c 1)] 0
            ]
          term := .br s!"entry_{i}" }
      , { label := s!"exit_{i}"
          term := .ret (some (.int w, .reg s!"prod{i}")) } ] }

/-- The deterministic 5,000-function `LLVMModule` fixture. -/
def fixture : LLVMModule :=
  { dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
    triple := "x86_64-unknown-linux-gnu"
    globals :=
      [ { name := "g_counter", ty := .int .i64, linkage := .internal
          init := some (.constInt .i64 0#64), align := 8 }
      , { name := "g_table"
          ty := .structFields false (.cons (.int .i32) (.cons (.ptr 0) .nil))
          linkage := .private_, isConstant := true, init := some .constZero, align := 16 }
      , { name := "g_ext", ty := .int .i64 } ]
    externs :=
      [ { name := "helper_double", retTy := .int .i64
          paramTys := [.int .i64, .ptr 0]
          retExtAttr := some .zeroext
          paramExtAttrs := [some .zeroext, none] } ]
    fns := (List.range 5000).map mkFn }

/-- 64-bit FNV-1a over the bytes of `s`, folding into `h`. -/
private def fnv1aString (h : UInt64) (s : String) : UInt64 :=
  let prime : UInt64 := 0x100000001B3
  s.foldl (fun acc c => (acc ^^^ c.toNat.toUInt64) * prime) h

/-- Render the fixture with `printer` for `rounds` rounds and fold all output bytes into one
64-bit digest; each round is XOR-mixed with a deterministic multiplier before the next. -/
def runRounds (printer : LLVMModule → String) (m : LLVMModule) (rounds : Nat) : UInt64 :=
  Id.run do
    let mut h : UInt64 := 0xCBF29CE484222325
    for r in [0:rounds] do
      let text := printer m
      h := fnv1aString h text
      h := (h ^^^ r.toUInt64) * 0x9E3779B97F4A7C15
    return h

/-- Render+digest rounds per CLI invocation (`WL-COMPILER-PPMODULE`). -/
def rounds : Nat := 50
-- ppbench:shared:end

-- ppbench:ref:begin
/-- The original `PP.ppModule` (`String.intercalate`) body, written inline. Do NOT replace this
with `PP.ppModule`: the `@[csimp]` rule `ppModule_eq_fast : PP.ppModule = ppModuleFast` must not
rewrite the reference printer. The generated C for this function calls `l_String_intercalate`. -/
def ppModuleUnfusedRef (m : LLVMModule) : String :=
  String.intercalate "\n" ([
    "target datalayout = \"" ++ m.dataLayout ++ "\"",
    "target triple = \"" ++ m.triple ++ "\""
  ] ++ m.globals.map PP.ppGlobal ++ m.externs.map PP.ppExtern ++ m.fns.map PP.ppFn)
-- ppbench:ref:end

-- ppbench:opt:begin
/-- The optimized printer: `PP.ppModule` is rewritten to `ppModuleFast` by `@[csimp]
ppModule_eq_fast`. The generated C for this function calls
`...LeanNative_Backend_LLVMAst_ppModuleFast`, not `...LeanNative_Backend_LLVMAst_PP_ppModule`. -/
def ppModuleFusedOpt (m : LLVMModule) : String := PP.ppModule m
-- ppbench:opt:end

end PPModuleBench

/-- CLI: `PPModuleBench ref` or `PPModuleBench opt` prints `1 0 <digest_u64>`. -/
def main (args : List String) : IO UInt32 := do
  let mode := args.headD "opt"
  let d ← match mode with
    | "ref" => pure (PPModuleBench.runRounds PPModuleBench.ppModuleUnfusedRef PPModuleBench.fixture PPModuleBench.rounds)
    | "opt" => pure (PPModuleBench.runRounds PPModuleBench.ppModuleFusedOpt PPModuleBench.fixture PPModuleBench.rounds)
    | other =>
      IO.eprintln s!"unknown mode {other}; expected ref or opt"
      return 2
  IO.println s!"1 0 {d}"
  return 0
