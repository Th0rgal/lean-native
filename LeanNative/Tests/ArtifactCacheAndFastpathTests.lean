import Lean
import LeanNative

/-!
# Runtime Fastpath, `--from-olean`, Per-Decl LLVM Cache & Zero-Trust CAS Tests

Verifies:
1. `LNIR0.Code` retains exact 13 constructors.
2. Pure-Lean BLAKE3 single-chunk & multi-chunk test vectors and RFC 8032 Ed25519 signature verification.
3. Pre-compiled runtime `.o` (`--lto=off`) and `.bc` (`--lto=thin`) discovery (`resolveRuntimeArtifact`,
   `resolveParRuntimeArtifact`, `findRuntimeArtifact`) + end-to-end native executable linking with zero
   `lean_native_rt.c` fallback compilation, plus clean `.c` fallback when prebuilt artifacts are absent.
4. Pre-elaborated `.olean` fast ingestion (`--from-olean` & `findFreshOlean?`), plus clean fallback to
   `withElaboratedFile` when `.olean` is absent, stale (older mtime than `.lean`), or corrupt.
5. Per-declaration `LNIR0 → LLVMAst` content-addressed cache hits & zero-TCB fail-closed fallback via
   `LLVMAst.Parse` + `VeIRValidator` when cache entries are corrupted, value-mutated, or poison-mutated.
6. Zero-Trust G10 `Schedule` certificate CAS (`checkScheduleLegal` fail-closed fallback to `.seq` on
   tampered non-associative or out-of-range worker witnesses) and signed Stage-4 receipt CAS.
-/

namespace LeanNative.Tests.ArtifactCacheAndFastpathTests

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Dataflow
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.LLVMLower
open LeanNative.Driver
open LeanNative.Driver.BuildExe
open LeanNative.Driver.ArtifactCache

-- 1. Strict `LNIR0.Code` 13-constructor governance lock
open Lean Elab Command in
run_cmd do
  let some (.inductInfo ind) := (← getEnv).find? ``LeanNative.IR.LNIR0.Code
    | throwError "missing LNIR0.Code inductive"
  unless ind.ctors.length == 13 do
    throwError s!"LNIR0.Code must have 13 constructors, got {ind.ctors.length}"

-- 2. Pure-Lean BLAKE3 official reference vectors (empty, 3-byte, "abc", 1025-byte, 2500-byte multi-chunk)
private def mkPatternBytes (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    b := b.push (i % 251).toUInt8
  return b

#guard blake3Str "" == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
#guard blake3Str "abc" == "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
#guard blake3Hex (mkPatternBytes 3) == "e1be4d7a8ab5560aa4199eea339849ba8e293d55ca0a81006726d184519e647f"
#guard blake3Hex (mkPatternBytes 1025) == "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"
#guard blake3Hex (mkPatternBytes 2500) == "95e809954ebdd862debeb347d5715c09e73d150cd0704d4bbd834993a730e2ff"
#guard isValidCasKey (blake3Str "abc")
#guard !isValidCasKey "../af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3"
#guard !isValidCasKey "AF1349B9F5F9A1A6A0404DEA36DCC9499BCB25C9ADC112B7CC9A93CAE41F3262"

-- 3. Pure-Lean RFC 8032 Ed25519 signing, verification, and Stage-4 receipt fail-closed guards
private def rfc8032SeedHex : String :=
  "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
private def rfc8032PubHex : String :=
  "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
private def rfc8032EmptySigHex : String :=
  "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
private def rfc8032AbcSigHex : String :=
  "80d724b01e7ca260f4cc7f8de7c95f73cfac615bab1f762b6435b6ec26c8cf6d2c758dae2f87399a8eeda1cbcd2835ac5ba66d6ecaa3aba5e567a751053dc207"

#guard Id.run do
  let some seed := hexToBytes? rfc8032SeedHex | return false
  let some expectedPub := hexToBytes? rfc8032PubHex | return false
  let some expectedSig0 := hexToBytes? rfc8032EmptySigHex | return false
  let some expectedSigAbc := hexToBytes? rfc8032AbcSigHex | return false
  let some (pub0, sig0) := Ed25519.signWithSeed? seed ByteArray.empty | return false
  let some (_, sigAbc) := Ed25519.signWithSeed? seed "abc".toUTF8 | return false
  let badSig := sigAbc.set! 10 (sigAbc.get! 10 ^^^ 0x01)
  let badPub := pub0.set! 0 (pub0.get! 0 ^^^ 0x01)
  return pub0 == expectedPub && sig0 == expectedSig0 && sigAbc == expectedSigAbc &&
    Ed25519.verify pub0 ByteArray.empty sig0 &&
    Ed25519.verify pub0 "abc".toUTF8 sigAbc &&
    !Ed25519.verify pub0 "abd".toUTF8 sigAbc &&
    !Ed25519.verify pub0 "abc".toUTF8 badSig &&
    !Ed25519.verify badPub "abc".toUTF8 sigAbc

#guard Id.run do
  let tHash := blake3Str "sample-target"
  let pHash := blake3Str "sample-policy"
  let key := stage4ReceiptKey compilerCacheVersion tHash pHash
  let pre := canonicalStage4KeyPreimage "lean-native" compilerCacheVersion tHash pHash
  if blake3Str pre != key then return false
  let unsigned : Stage4Receipt := {
    receiptKey := key
    targetBlake3 := tHash
    policyBlake3 := pHash
    status := "pass"
    createdAt := 1700000000
    summaryJson := "{\"ok\":true}"
  }
  -- Unsigned receipt MUST be rejected fail-closed!
  if verifyStage4Receipt key tHash pHash rfc8032PubHex unsigned then return false
  let some signed := signStage4Receipt rfc8032SeedHex unsigned | return false
  let some reparsed := parseStage4Receipt? signed.toJson | return false
  let wrongPub := blake3Str "untrusted-key"
  let tamperedSummary := { reparsed with summaryJson := "{\"ok\":false}" }
  let tamperedFail := { reparsed with status := "fail" }
  return verifyStage4Receipt key tHash pHash rfc8032PubHex reparsed &&
    !verifyStage4Receipt key tHash pHash wrongPub reparsed &&
    !verifyStage4Receipt key tHash pHash rfc8032PubHex tamperedSummary &&
    !verifyStage4Receipt key tHash pHash rfc8032PubHex tamperedFail

-- 4. `VeIRValidator` zero-TCB rejection of unmasked-shift poison mutant & wrong-value LLVM IR mutant
private def sampleShiftDecl : LNIR0.Decl := {
  name := "l_shiftProbe"
  params := [{ id := 0, name := "a", ty := .scalar .i64 }, { id := 1, name := "b", ty := .scalar .i64 }]
  retTy := .scalar .i64
  body := .letOp 2 (.scalar .i64) (.shl .i64) [0, 1] (.ret 2)
}

#guard Id.run do
  let localSigs := [(sampleShiftDecl.name, [LNIRType.scalar .i64, .scalar .i64], LNIRType.scalar .i64)]
  let some (goodFn, _, goodMod) := renderSingleDeclLLVMModule? .x86_64 localSigs [] sampleShiftDecl
    | return false
  if !verifyLeafFnVeIR sampleShiftDecl goodFn then return false
  if (verifyCachedDeclLLVM? .x86_64 localSigs [] sampleShiftDecl (PP.ppModule goodMod)).isNone then
    return false
  -- Poison mutant: unmasked `shl i64 %v0_0, %v1_1` (valid LLVM syntax, agrees for b < 64, poison at b = 64!)
  let poisonFn : LLVMFn := {
    retTy := .int .i64
    name := "l_shiftProbe"
    params := [{ ty := .int .i64, name := "v0_0" }, { ty := .int .i64, name := "v1_1" }]
    blocks := [{
      label := "entry"
      phis := []
      body := [.shl "t2" .none .i64 (.reg "v0_0") (.reg "v1_1")]
      term := .ret (some (.int .i64, .reg "t2"))
    }]
  }
  let poisonMod : LLVMModule := { goodMod with fns := [poisonFn] }
  let poisonText := PP.ppModule poisonMod
  -- `LLVMAst.parseModule` succeeds on `poisonText`, proving `VeIRValidator` is what catches the poison mutant!
  let parsesOk := (LeanNative.Backend.LLVMAst.parseModule poisonText).isSome
  let veirRejectsPoison := !verifyLeafFnVeIR sampleShiftDecl poisonFn
  let cacheGateRejectsPoison := (verifyCachedDeclLLVM? .x86_64 localSigs [] sampleShiftDecl poisonText).isNone
  -- Value mutant: `ret i64 999`
  let constMutantFn : LLVMFn := {
    poisonFn with
    blocks := [{ label := "entry", phis := [], body := [], term := .ret (some (.int .i64, .constInt .i64 999#64)) }]
  }
  let constMutantText := PP.ppModule { goodMod with fns := [constMutantFn] }
  return parsesOk && veirRejectsPoison && cacheGateRejectsPoison &&
    !verifyLeafFnVeIR sampleShiftDecl constMutantFn &&
    (verifyCachedDeclLLVM? .x86_64 localSigs [] sampleShiftDecl constMutantText).isNone

-- 5. Runtime search directory ordering checks
#guard Id.run do
  let dirs := defaultRuntimeSearchDirs (some (System.FilePath.mk "/usr/local/bin")) (some "/custom/rt")
  return dirs.contains (System.FilePath.mk "/custom/rt") &&
    dirs.contains (System.FilePath.mk "/opt/leanci-nix/share/lean-native/runtime") &&
    dirs.contains (System.FilePath.mk "/usr/local/bin/../share/lean-native/runtime") &&
    dirs.contains (System.FilePath.mk "runtime")

-- 6. End-to-end IO tests: prebuilt `.o`/`.bc` discovery & linking, `--from-olean` hit + stale/absent/corrupt
--    fallback, per-decl LLVM cache hit + tampered fail-closed fallback, G10 Schedule cert CAS, Stage-4 receipt CAS
open Lean Elab Command in
run_cmd liftTermElabM do
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let nonce ← IO.monoNanosNow
  let workDir := System.FilePath.mk s!"{tmpBase}/ln-fastpath-cas-test-{nonce}"
  IO.FS.createDirAll workDir
  try
    -- A. Pre-compiled runtime `.o` (`lto=off`) and `.bc` (`lto=thin`) discovery & isolated link test
    let rtDirOnlyPrebuilt := workDir / "rt_prebuilt_only"
    let rtDirOnlyC := workDir / "rt_c_only"
    IO.FS.createDirAll rtDirOnlyPrebuilt
    IO.FS.createDirAll rtDirOnlyC
    let realRtC ← resolveRuntimeCPath
    let rtCContent ← IO.FS.readFile realRtC
    IO.FS.writeFile (rtDirOnlyC / "lean_native_rt.c") rtCContent
    IO.FS.writeFile (rtDirOnlyC / "lean_native_par_rt.c") "int ln_par_stub(void) { return 0; }\n"

    -- Fallback to `.c` when `.o`/`.bc` are absent
    let fbOff ← findRuntimeArtifact [rtDirOnlyPrebuilt, rtDirOnlyC] "off" "lean_native_rt"
    let fbThin ← findRuntimeArtifact [rtDirOnlyPrebuilt, rtDirOnlyC] "thin" "lean_native_rt"
    let fbPar ← findRuntimeArtifact [rtDirOnlyPrebuilt, rtDirOnlyC] "off" "lean_native_par_rt"
    unless fbOff == .cSource (rtDirOnlyC / "lean_native_rt.c") &&
           fbThin == .cSource (rtDirOnlyC / "lean_native_rt.c") &&
           fbPar == .cSource (rtDirOnlyC / "lean_native_par_rt.c") do
      throwError s!"expected .cSource fallback when prebuilt artifacts are absent, got {repr fbOff} / {repr fbThin}"

    -- Pre-compile `lean_native_rt.o` and `lean_native_rt.bc` into `rtDirOnlyPrebuilt` (which has NO `.c` file!)
    let sysroot ← resolveLeanSysroot
    let clangBin ← resolveClangBin sysroot
    let includeDir := (sysroot / "include").toString
    let clangBuiltinInc := sysroot / "include" / "clang"
    let bundledIncFlags : Array String :=
      if clangBin == (sysroot / "bin" / "clang").toString && (← clangBuiltinInc.pathExists) then
        #["-isystem", clangBuiltinInc.toString]
      else #[]
    let preObj := rtDirOnlyPrebuilt / "lean_native_rt.o"
    let preBc := rtDirOnlyPrebuilt / "lean_native_rt.bc"
    let _ ← runCheckedCmd clangBin (#["-c", "-O2", "-I", includeDir] ++ bundledIncFlags ++
      #[realRtC.toString, "-o", preObj.toString])
    let _ ← runCheckedCmd clangBin (#["-c", "-emit-llvm", "-O2", "-I", includeDir] ++ bundledIncFlags ++
      #[realRtC.toString, "-o", preBc.toString])

    let hitOff ← findRuntimeArtifact [rtDirOnlyPrebuilt, rtDirOnlyC] "off" "lean_native_rt"
    let hitThin ← findRuntimeArtifact [rtDirOnlyPrebuilt, rtDirOnlyC] "thin" "lean_native_rt"
    unless hitOff == .prebuiltObject preObj && hitThin == .prebuiltBitcode preBc do
      throwError s!"prebuilt runtime discovery mismatch: off={repr hitOff}, thin={repr hitThin}"

    -- B. `--from-olean` pre-elaborated ingestion (without `.lean` source!) + absent/stale/corrupt fallback
    let oleanDir := workDir / "oleans"
    IO.FS.createDirAll oleanDir
    let leanBin := (sysroot / "bin" / "lean").toString
    let fastModSrc := workDir / "FastPrebuiltProbe.lean"
    let fastModOlean := oleanDir / "FastPrebuiltProbe.olean"
    IO.FS.writeFile fastModSrc
      ("@[noinline] def mulAdd (a b : UInt64) : UInt64 := a * b + 7\n" ++
       "def addNatPair (x y : Nat) : Nat := Nat.add x y\n" ++
       "def main : IO Unit := IO.println s!\"{mulAdd 5 7} {addNatPair 19 23}\"\n")
    let _ ← runCheckedCmd leanBin #["-R", workDir.toString, "-o", fastModOlean.toString, fastModSrc.toString]
    -- Delete `FastPrebuiltProbe.lean` so `withElaboratedFile` CANNOT run: proves 100% `.olean`-only ingestion!
    IO.FS.removeFile fastModSrc

    let casDir := workDir / "cas"
    let childEnv : Array (String × Option String) := #[
      ("LEAN_PATH", some oleanDir.toString),
      ("LEAN_NATIVE_RUNTIME_DIR", some rtDirOnlyPrebuilt.toString),
      ("LEAN_NATIVE_CACHE_DIR", some casDir.toString),
      ("LEAN_NATIVE_TELEMETRY", some "off")
    ]
    let cliBin := System.FilePath.mk ".lake/build/bin/lean-native"
    if ← cliBin.pathExists then
      -- 1) Build with `--from-olean FastPrebuiltProbe --lto=off` (exercises `.prebuiltObject` + `.olean` + Stage-4 receipt!)
      let outBinOff := workDir / "fast_prebuilt_off"
      let recOutOff := workDir / "stage4_off.json"
      let buildOff ← IO.Process.output {
        cmd := cliBin.toString
        args := #["build-exe", "--from-olean", "FastPrebuiltProbe", "--backend=hybrid",
                  "--lto=off", "--receipt-out", recOutOff.toString, "-o", outBinOff.toString]
        env := childEnv
      }
      unless buildOff.exitCode == 0 do
        throwError s!"build-exe --from-olean --lto=off failed: {buildOff.stderr}"
      let runOff ← IO.Process.output { cmd := outBinOff.toString, args := #[] }
      unless runOff.exitCode == 0 && runOff.stdout == "42 42\n" do
        throwError s!"prebuilt .o + --from-olean binary bad output: {runOff.stdout.quote}"
      unless ← recOutOff.pathExists do
        throwError "Stage-4 --receipt-out file was not emitted"
      let some stage4Parsed := parseStage4Receipt? (← IO.FS.readFile recOutOff)
        | throwError "Stage-4 --receipt-out JSON failed to parse"
      unless stage4Parsed.status == "pass" && isValidCasKey stage4Parsed.receiptKey &&
             (← (receiptCachePath casDir stage4Parsed.receiptKey).pathExists) do
        throwError "Stage-4 receipt missing from LEAN_NATIVE_CACHE_DIR/receipts/<key>.json"

      -- 2) Build with `--from-olean FastPrebuiltProbe --lto=thin` (exercises `.prebuiltBitcode` + warm decl cache!)
      let outBinThin := workDir / "fast_prebuilt_thin"
      let buildThin ← IO.Process.output {
        cmd := cliBin.toString
        args := #["build-exe", "--from-olean", "FastPrebuiltProbe", "--backend=hybrid",
                  "--lto=thin", "-o", outBinThin.toString]
        env := childEnv
      }
      unless buildThin.exitCode == 0 do
        throwError s!"build-exe --from-olean --lto=thin failed: {buildThin.stderr}"
      let runThin ← IO.Process.output { cmd := outBinThin.toString, args := #[] }
      unless runThin.exitCode == 0 && runThin.stdout == "42 42\n" do
        throwError s!"prebuilt .bc + --from-olean ThinLTO binary bad output: {runThin.stdout.quote}"

      -- 3) Absent `.olean` clean fallback to `withElaboratedFile`
      let absentSrc := workDir / "AbsentOleanFallback.lean"
      IO.FS.writeFile absentSrc "def main : IO Unit := IO.println \"absent_ok\"\n"
      let absentBin := workDir / "absent_bin"
      let buildAbsent ← IO.Process.output {
        cmd := cliBin.toString
        args := #["build-exe", absentSrc.toString, "--from-olean", "NoSuchPrebuiltModule",
                  "--backend=hybrid", "-o", absentBin.toString]
        env := childEnv
      }
      unless buildAbsent.exitCode == 0 do
        throwError s!"absent .olean fallback failed: {buildAbsent.stderr}"
      let runAbsent ← IO.Process.output { cmd := absentBin.toString, args := #[] }
      unless runAbsent.exitCode == 0 && runAbsent.stdout == "absent_ok\n" do
        throwError s!"absent .olean fallback wrong output: {runAbsent.stdout.quote}"

      -- 4) Stale `.olean` clean fallback to `withElaboratedFile` (must run updated `.lean`, never stale `.olean`!)
      let staleSrc := workDir / "StaleOleanProbe.lean"
      let staleOlean := oleanDir / "StaleOleanProbe.olean"
      IO.FS.writeFile staleSrc
        ("@[noinline] def val : UInt64 := 11\ndef main : IO Unit := IO.println s!\"{val}\"\n")
      let _ ← runCheckedCmd leanBin #["-R", workDir.toString, "-o", staleOlean.toString, staleSrc.toString]
      let _ ← runCheckedCmd "touch" #["-d", "2020-01-01T00:00:00Z", staleOlean.toString]
      IO.FS.writeFile staleSrc
        ("@[noinline] def val : UInt64 := 99\ndef main : IO Unit := IO.println s!\"{val}\"\n")
      let staleBin := workDir / "stale_bin"
      let buildStale ← IO.Process.output {
        cmd := cliBin.toString
        args := #["build-exe", staleSrc.toString, "--backend=hybrid", "-o", staleBin.toString]
        env := childEnv.push ("LEAN_NATIVE_USE_PREBUILT_OLEAN", some "1")
      }
      unless buildStale.exitCode == 0 do
        throwError s!"stale .olean fallback failed: {buildStale.stderr}"
      let runStale ← IO.Process.output { cmd := staleBin.toString, args := #[] }
      unless runStale.exitCode == 0 && runStale.stdout == "99\n" do
        throwError s!"stale .olean was not bypassed! stdout={runStale.stdout.quote}"

      -- 5) Corrupt `.olean` clean fallback to `withElaboratedFile` (even with `"olean"` magic prefix!)
      let corruptSrc := workDir / "CorruptOleanProbe.lean"
      let corruptOlean := oleanDir / "CorruptOleanProbe.olean"
      IO.FS.writeFile corruptSrc "def main : IO Unit := IO.println \"corrupt_recovered\"\n"
      IO.FS.writeFile corruptOlean "olean\x02CORRUPT_BODY_PAYLOAD"
      let corruptBin := workDir / "corrupt_bin"
      let buildCorrupt ← IO.Process.output {
        cmd := cliBin.toString
        args := #["build-exe", corruptSrc.toString, "--from-olean", "CorruptOleanProbe",
                  "--backend=hybrid", "-o", corruptBin.toString]
        env := childEnv
      }
      unless buildCorrupt.exitCode == 0 do
        throwError s!"corrupt .olean fallback failed: {buildCorrupt.stderr}"
      let runCorrupt ← IO.Process.output { cmd := corruptBin.toString, args := #[] }
      unless runCorrupt.exitCode == 0 && runCorrupt.stdout == "corrupt_recovered\n" do
        throwError s!"corrupt .olean fallback wrong output: {runCorrupt.stdout.quote}"

    -- C. Direct per-declaration `LNIR0 → LLVMAst` cache hit + tampered-cache fail-closed fallback
    let declAdd : LNIR0.Decl := {
      name := "l_cachedAdd"
      params := [{ id := 0, name := "x", ty := .scalar .i64 }, { id := 1, name := "y", ty := .scalar .i64 }]
      retTy := .scalar .i64
      body := .letOp 2 (.scalar .i64) (.add .i64) [0, 1] (.ret 2)
    }
    let testMod : LNIR0.Module := { moduleName := "CacheTest", decls := [declAdd, sampleShiftDecl] }
    let unitCas := workDir / "unit_cas"

    -- Run 1 (cold): 2 misses, 0 hits, 0 tampered fallbacks
    let some (llCold, stCold) ← emitCachedModuleLLVMExtAttr? testMod .x86_64 "off" (some unitCas)
      | throwError "cold emitCachedModuleLLVMExtAttr? returned none"
    unless stCold.declMisses == 2 && stCold.declHits == 0 && stCold.tamperedFallbacks == 0 do
      throwError s!"unexpected cold cache stats: {repr stCold}"

    -- Run 2 (warm): 0 misses, 2 hits, 0 tampered fallbacks, byte-identical LLVM IR
    let some (llWarm, stWarm) ← emitCachedModuleLLVMExtAttr? testMod .x86_64 "off" (some unitCas)
      | throwError "warm emitCachedModuleLLVMExtAttr? returned none"
    unless stWarm.declHits == 2 && stWarm.declMisses == 0 && stWarm.tamperedFallbacks == 0 && llWarm == llCold do
      throwError s!"unexpected warm cache stats or LLVM drift: {repr stWarm}"

    -- Run 3 (tampered syntax in `l_cachedAdd` cache entry): MUST reject & fall back fail-closed to fresh `lowerDeclToFn`!
    let localSigs := testMod.decls.map fun d => (d.name, d.params.map (·.ty), d.retTy)
    let addKey := declCacheKey compilerCacheVersion .x86_64 "off" localSigs [] declAdd
    let addPath := declCachePath unitCas addKey
    IO.FS.writeFile addPath "TAMPERED_INVALID_LLVM_IR"
    let some (llHealed1, stTamper1) ← emitCachedModuleLLVMExtAttr? testMod .x86_64 "off" (some unitCas)
      | throwError "tampered-syntax emitCachedModuleLLVMExtAttr? failed instead of falling back"
    unless stTamper1.declHits == 1 && stTamper1.tamperedFallbacks == 1 && llHealed1 == llCold do
      throwError s!"expected 1 hit + 1 tamperedFallback + exact healed LLVM IR, got {repr stTamper1}"

    -- Run 4 (tampered valid-syntax wrong-value LLVM IR `sub` instead of `add`): MUST reject & fall back fail-closed!
    let subMutantDecl : LNIR0.Decl := {
      declAdd with body := .letOp 2 (.scalar .i64) (.sub .i64) [0, 1] (.ret 2)
    }
    let some (_, _, subMutantMod) := renderSingleDeclLLVMModule? .x86_64 localSigs [] subMutantDecl
      | throwError "failed to render subMutantMod"
    IO.FS.writeFile addPath (PP.ppModule subMutantMod)
    let some (llHealed2, stTamper2) ← emitCachedModuleLLVMExtAttr? testMod .x86_64 "off" (some unitCas)
      | throwError "tampered-semantics emitCachedModuleLLVMExtAttr? failed instead of falling back"
    unless stTamper2.declHits == 1 && stTamper2.tamperedFallbacks == 1 && llHealed2 == llCold do
      throwError s!"VeIRValidator/exact check failed to reject semantic mutant in cache: {repr stTamper2}"

    -- D. Zero-Trust G10 `Schedule` Certificate CAS (`checkScheduleLegal` fail-closed fallback to `.seq`)
    let assocPlan := DataflowPlan.fusedMapReduce 10000000 0 .square .u64Add
    let nonAssocPlan := DataflowPlan.fusedMapReduce 10000000 0 .square .u64Sub
    let hw8 : HardwareProfile := { cpuCores := 8 }
    let (schedCold, hit0) ← resolveCachedSchedule assocPlan hw8 {} (some unitCas)
    let (schedWarm, hit1) ← resolveCachedSchedule assocPlan hw8 {} (some unitCas)
    unless schedCold == .parChunked 8 && !hit0 && schedWarm == .parChunked 8 && hit1 do
      throwError s!"G10 schedule CAS cold/warm mismatch: cold={repr schedCold}/{hit0}, warm={repr schedWarm}/{hit1}"

    -- Before vector proposals, a range map could cache a perfectly legal sequential witness.
    let mapPlan := DataflowPlan.rangeMap 512 .index
    let vectorHw : HardwareProfile := {cpuCores := 2, gpuCores := 64, spawnOverheadNs := 0}
    let oldKey := blake3Str
      s!"lean-native.g10-schedule.v1|plan=rangeMap(512,{reprStr ScalarFn1.index})|cores=2|gpu=64|simd=1|ovh=0|cost=1"
    writeFileAtomic (certCachePath unitCas oldKey) (encodeScheduleCertEnvelope .seq)
    -- The v2 policy key predates compiler isolation. Even a current envelope under
    -- this key must miss, so only v3 can seed the warm read below.
    let policyKey := blake3Str
      s!"lean-native.g10-schedule.v2|plan=rangeMap(512,{reprStr ScalarFn1.index})|cores=2|gpu=64|simd=1|ovh=0|cost=1"
    writeFileAtomic (certCachePath unitCas policyKey) (encodeScheduleCertEnvelope (.gpuGrid 64))
    let cold ← resolveCachedSchedule mapPlan vectorHw {} (some unitCas)
    let warm ← resolveCachedSchedule mapPlan vectorHw {} (some unitCas)
    logInfo m!"G10 legacy seq, current cold={repr cold}, warm={repr warm}"
    unless cold == (Schedule.gpuGrid 64, false) && warm == (Schedule.gpuGrid 64, true) do
      throwError "legacy schedule certificate blocked current vector policy"

    -- These certificates are semantically legal, but their shortest jobs miss 30 us.
    let hw2 : HardwareProfile := { cpuCores := 2, spawnOverheadNs := 0, elemCostNs := 1 }
    let shortChunk := DataflowPlan.fusedMapReduce 59999 17 .square .u64Add
    let shortTree := DataflowPlan.rangeReduce 65537 17 .u64Add
    let shortDescendant := DataflowPlan.rangeReduce 300000 17 .u64Add
    -- These meet the minimum quantum but tie sequential work at the largest job.
    let default2 : HardwareProfile := {cpuCores := 2}
    let doubleCost := {default2 with elemCostNs := 2}
    let tiedTree := DataflowPlan.rangeReduce 115536 17 .u64Add
    let tiedChunk := DataflowPlan.fusedMapReduce 50001 17 .square .u64Add
    for (plan, candidate, hw) in [(shortChunk, Schedule.parChunked 2, hw2),
        (shortTree, .treeReduce 2, hw2), (tiedTree, .treeReduce 2, default2),
        (tiedChunk, .parChunked 2, doubleCost), (shortDescendant, .treeReduce 4, {hw2 with cpuCores := 4})] do
      unless checkScheduleLegal plan {} candidate do
        throwError "expected a legal schedule below the fork threshold"
      writeFileAtomic (certCachePath unitCas (scheduleCertKey plan hw)) (encodeScheduleCertEnvelope candidate)
      let (actual, hit) ← resolveCachedSchedule plan hw {} (some unitCas)
      unless actual == .seq && !hit do
        throwError s!"unprofitable cached schedule accepted: {repr actual}/{hit}"

      logInfo m!"rejected stale {repr candidate} on {hw.cpuCores} cores (spawn={hw.spawnOverheadNs}, cost={hw.elemCostNs}): {repr actual}, hit={hit}"

    for (plan, candidate, hw) in [(DataflowPlan.rangeReduce 115537 17 .u64Add, Schedule.treeReduce 2, default2),
        (.fusedMapReduce 50002 17 .square .u64Add, .parChunked 2, doubleCost)] do
      writeFileAtomic (certCachePath unitCas (scheduleCertKey plan hw)) (encodeScheduleCertEnvelope candidate)
      let (actual, hit) ← resolveCachedSchedule plan hw {} (some unitCas)
      unless actual == candidate && hit do
        throwError s!"profitable cached schedule missed: {repr actual}/{hit}"
      logInfo m!"accepted profitable {repr actual}, hit={hit}"

    -- Tamper cached schedule certificate for `nonAssocPlan` (`u64Sub`) to claim illegal `.parChunked 8`:
    -- `checkScheduleLegal` MUST reject it and fall back fail-closed to `.seq`!
    let subCertKey := scheduleCertKey nonAssocPlan hw8
    writeFileAtomic (certCachePath unitCas subCertKey) (encodeScheduleCertEnvelope (.parChunked 8))
    let (subSched, subHit) ← resolveCachedSchedule nonAssocPlan hw8 {} (some unitCas)
    unless subSched == .seq && !subHit do
      throwError s!"tampered non-associative G10 schedule cert was NOT rejected: {repr subSched}/{subHit}"

    let validCert := encodeScheduleCertEnvelope .seq
    unless (verifyScheduleCertEnvelope? assocPlan {} validCert).isSome do
      throwError "valid schedule certificate rejected"
    for stale in [validCert.replace Lean.toolchain "leanprover/lean4:v0.0.0",
                  validCert.replace compilerCacheVersion "unknown-compiler"] do
      if (verifyScheduleCertEnvelope? assocPlan {} stale).isSome then
        throwError "schedule certificate from another compiler accepted"
    -- Tamper cached schedule certificate for `assocPlan` to claim illegal `.parChunked 64` (> maxWorkers = 16):
    let addCertKey := scheduleCertKey assocPlan hw8
    writeFileAtomic (certCachePath unitCas addCertKey) (encodeScheduleCertEnvelope (.parChunked 64))
    let (overWorkerSched, overHit) ← resolveCachedSchedule assocPlan hw8 {} (some unitCas)
    unless overWorkerSched == .seq && !overHit do
      throwError s!"tampered out-of-bounds worker G10 schedule cert was NOT rejected: {repr overWorkerSched}/{overHit}"

    -- E. Signed Stage-4 Receipt lookup + tamper rejection on disk
    let tgtDig := blake3Str "stage4-disk-target"
    let polDig := blake3Str "stage4-disk-policy"
    let dummyRec : BackendReceipt := {
      mode := .hybrid, moduleName := "DiskTest", provedDecls := ["l_cachedAdd"],
      compiledDecls := ["l_cachedAdd"], fallbackDecls := ["_lean_main"], fullyProvedClosure := false
    }
    let recKey := stage4ReceiptKey compilerCacheVersion tgtDig polDig
    let baseS4 : Stage4Receipt := {
      receiptKey := recKey, targetBlake3 := tgtDig, policyBlake3 := polDig,
      status := "pass", createdAt := 42, summaryJson := dummyRec.toJson
    }
    let some signedS4 := signStage4Receipt rfc8032SeedHex baseS4
      | throwError "signStage4Receipt returned none"
    writeFileAtomic (receiptCachePath unitCas recKey) (signedS4.toJson ++ "\n")
    let hitValid ← lookupVerifiedStage4Receipt? tgtDig polDig (some rfc8032PubHex) (some unitCas)
    let hitWrongKey ← lookupVerifiedStage4Receipt? tgtDig polDig (some (blake3Str "wrong")) (some unitCas)
    unless hitValid.isSome && hitWrongKey.isNone do
      throwError "Stage-4 disk receipt verification mismatch"
    -- Tamper disk receipt signature by 1 hex character -> MUST fail closed (`none`)!
    let badSigS4 := { signedS4 with signatureHex := "00" ++ (signedS4.signatureHex.drop 2).toString }
    writeFileAtomic (receiptCachePath unitCas recKey) (badSigS4.toJson ++ "\n")
    let hitTamperedSig ← lookupVerifiedStage4Receipt? tgtDig polDig (some rfc8032PubHex) (some unitCas)
    unless hitTamperedSig.isNone do
      throwError "Stage-4 disk receipt accepted tampered signature!"
  finally
    try IO.FS.removeDirAll workDir catch _ => pure ()

end LeanNative.Tests.ArtifactCacheAndFastpathTests
