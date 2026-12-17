import LeanNative.Proofs.Ingest.IngestCert
import LeanNative.Proofs.Continuity.RV32EmitSailBridge
import LeanNative.Proofs.RV32Scalar
import LeanNative.Proofs.AxiomAudit
import Lean

/-!
# Spec Lock for Wave T5b (`WaveT5bRV32BridgeSpecLock`)

Verifies at compile time that:
1. Live `Lean.Elab.process` + `LCNFIngest.ingestLocalImpureModule` on
   `LeanNative/Tests/RV32Kernels.lean` produces `0` ingest fallbacks, matches
   `rv32KernelsRawModule` via `moduleExactEq`, and passes `IngestCert.validateDecl = true`
   across all 30 impure declarations.
2. `LeanNative.Proofs.Continuity.RV32EmitSailBridge` proves pure-kernel cross-semantic
   composition bridging `LNIR0` (`OmniEval`) -> `emitModuleLLVMExtAttr? _ .riscv64` ->
   parsed `LLVMAst.execFn` directly to `LeanNative.RV32Scalar.FirstExit` (`RV32Memory.run`
   over the `clang-18 --target=riscv32-unknown-elf` static ELF `.text` bytes `mixPC`/`mixBytes`,
   `differencePC`/`differenceBytes`, `maskedRotatePC`/`maskedRotateBytes`), exposing the
   explicit cross-semantic equality `res = s'.regs 10` (`= spec value`), together with
   non-vacuity witnesses for the admitted initial RV32 CPU state hypotheses.
   (The downstream `RV32Scalar.FirstExit -> Sail RV32IMAC` refinement lives in
   `verification/rv32-sail`.)
3. Binary-mutation negative control refutes `FirstExit imageUsesRVC` when the RV32 conditional
   branch byte in `differenceBytes` is flipped (`0x66 -> 0x76`, `bltu -> bgeu`).
4. All locked theorems are registered in `AxiomAudit.pureKernelTheorems` with `0` non-standard
   axioms.
-/

namespace LeanNative.Tests.WaveT5bRV32BridgeSpecLock

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Backend.TargetIR
open LeanNative.Backend.LLVMAst
open LeanNative.Backend.ExtAttrs
open LeanNative.Semantics
open LeanNative.Proofs.Ingest
open LeanNative.Proofs.Continuity

open Lean Elab Command in
run_cmd do
  let baseEnv ← getEnv
  let declExactEq (a b : LNIR0.Decl) : Bool :=
    a.name == b.name &&
    decide (a.params = b.params) &&
    decide (a.retTy = b.retTy) &&
    a.recursive == b.recursive &&
    decide (encCode a.body = encCode b.body)
  let moduleExactEq (a b : LNIR0.Module) : Bool :=
    a.moduleName == b.moduleName &&
    a.decls.length == b.decls.length &&
    (a.decls.zip b.decls).all (fun (x, y) => declExactEq x y) &&
    decide (a.externSigs = b.externSigs) &&
    a.constReads == b.constReads
  let collectImpureAndCallees :
      CoreM (List (Compiler.LCNF.Decl .impure) × List (Name × CalleeInfo)) := do
    let env ← getEnv
    let impureDecls := (Compiler.LCNF.impureExt.getState env).toList.map Prod.snd
    let localNames := impureDecls.map (·.name)
    let mut calleeNames : List Name := []
    for d in impureDecls do
      if let .code code := d.value then
        for n in collectCalleeNames 16384 code do
          if !calleeNames.contains n && (matchScalarPrimOp? n).isNone then
            calleeNames := calleeNames ++ [n]
    let mut callees : List (Name × CalleeInfo) := []
    for n in calleeNames do
      if let some info ← calleeInfo? "" localNames n then
        callees := callees ++ [(n, info)]
    return (impureDecls, callees)
  -- Elaborate the exact `RV32Kernels.lean` source under a fresh root namespace prefix so
  -- `Elab.process` succeeds even though `LeanNative.Tests.RV32Kernels` is already imported in
  -- `baseEnv`, then strip the synthetic prefix when comparing against `rv32KernelsRawModule`
  -- while validating every live impure declaration against its own unstripped ingested `LNIR0.Decl`.
  let livePfx := "LiveCheck"
  let liveSymPfx := s!"l_{livePfx}_"
  let stripSym (s : String) : String :=
    if s.startsWith liveSymPfx then "l_" ++ (s.drop liveSymPfx.length).toString else s
  let rec stripCode : LNIR0.Code → LNIR0.Code
    | .letLit v t l k => .letLit v t l (stripCode k)
    | .letOp v t op args k => .letOp v t op args (stripCode k)
    | .alloc v tag objs scs k => .alloc v tag objs scs (stripCode k)
    | .reuse v slot tag objs scs k => .reuse v slot tag objs scs (stripCode k)
    | .call v t fn args k => .call v t (stripSym fn) args (stripCode k)
    | .rcInc v n k => .rcInc v n (stripCode k)
    | .rcDec v n k => .rcDec v n (stripCode k)
    | .cases s alts def? =>
      .cases s (alts.map fun
        | .ctorAlt tag obs scs k => .ctorAlt tag obs scs (stripCode k)
        | .litAlt l k => .litAlt l (stripCode k)) (def?.map stripCode)
    | .jp j ps body k => .jp j ps (stripCode body) (stripCode k)
    | .jmp j args => .jmp j args
    | .guard cond fast fb => .guard cond (stripCode fast) (stripCode fb)
    | .ret v => .ret v
    | .unreachable => .unreachable
  let stripDecl (d : LNIR0.Decl) : LNIR0.Decl :=
    { d with name := stripSym d.name, body := stripCode d.body }
  let stripMod (m : LNIR0.Module) : LNIR0.Module :=
    { m with
      decls := m.decls.map stripDecl
      externSigs := m.externSigs.map fun (n, ps, rt) => (stripSym n, ps, rt) }
  let runOnSource {α : Type} (fileName : String) (src : String) (act : CoreM α) : IO α := do
    let opts : Options := {}
    let (env, msgs) ← Elab.process src baseEnv opts (some fileName)
    if msgs.hasErrors then
      let errs ← (msgs.toList.filter (·.severity == .error)).mapM (·.toString)
      throw <| IO.userError s!"Elab.process failed on {fileName}: {String.intercalate "; " errs}"
    let ctx : Core.Context := { fileName := fileName, fileMap := src.toFileMap, options := opts }
    Prod.fst <$> act.toIO ctx { env := env }

  let rv32Src ← IO.FS.readFile rv32KernelsPath
  let wrappedSrc := s!"namespace {livePfx}\n" ++ rv32Src ++ s!"\nend {livePfx}\n"
  let (rawRv32, fbRv32, impureRv32, calleesRv32) ← Lean.Elab.Command.liftTermElabM <|
    (runOnSource rv32KernelsPath wrappedSrc do
      let (m, fbs) ← ingestLocalImpureModule rv32KernelsPath ""
      let (imp, cs) ← collectImpureAndCallees
      return (m, fbs, imp, cs) : IO _)
  unless fbRv32.isEmpty do
    throwError s!"[WaveT5bRV32BridgeSpecLock] RV32Kernels.lean unexpected ingest fallbacks: {fbRv32}"
  let stripped := stripMod rawRv32
  let sortByName (m : LNIR0.Module) : LNIR0.Module :=
    { m with
      decls := (m.decls.toArray.qsort (fun a b => a.name < b.name)).toList
      externSigs := (m.externSigs.toArray.qsort (fun a b => a.1 < b.1)).toList }
  let s1 := sortByName stripped
  let s2 := sortByName rv32KernelsRawModule
  unless moduleExactEq s1 s2 do
    throwError s!"[WaveT5bRV32BridgeSpecLock] RV32Kernels.lean ingested module diverged from rv32KernelsRawModule"
  unless impureRv32.length == 30 do
    throwError s!"[WaveT5bRV32BridgeSpecLock] RV32Kernels.lean expected 30 impure declarations, got {impureRv32.length}"
  for srcDecl in impureRv32 do
    let sym := mangleDeclName "" srcDecl.name
    let some lnDecl := rawRv32.findDecl? sym
      | throwError s!"[WaveT5bRV32BridgeSpecLock] RV32Kernels.lean missing ingested declaration {sym}"
    unless validateDecl srcDecl lnDecl "" 16384 calleesRv32 do
      throwError s!"[WaveT5bRV32BridgeSpecLock] IngestCert.validateDecl failed on {sym}"

private theorem lock_rv32_mix_initState_nonvacuous :
    ∀ (x y : UInt32),
      let s := rv32InitState LeanNative.RV32Kernels.mixPC x y
      let fetch := LeanNative.RV32Scalar.image LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes
      s.pc = LeanNative.RV32Kernels.mixPC ∧
      s.regs 10 = x ∧
      s.regs 11 = y ∧
      LeanNative.RV32Scalar.aligned LeanNative.RV32Kernels.imageUsesRVC (s.regs 1) ∧
      LeanNative.RV32Scalar.image LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes (s.regs 1) = none ∧
      LeanNative.RV32Leaf.Loaded fetch LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes :=
  @LeanNative.Proofs.Continuity.rv32_mix_initState_nonvacuous

private theorem lock_rv32_difference_initState_nonvacuous :
    ∀ (x y : UInt32),
      let s := rv32InitState LeanNative.RV32Kernels.differencePC x y
      let fetch := LeanNative.RV32Scalar.image LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes
      s.pc = LeanNative.RV32Kernels.differencePC ∧
      s.regs 10 = x ∧
      s.regs 11 = y ∧
      LeanNative.RV32Scalar.aligned LeanNative.RV32Kernels.imageUsesRVC (s.regs 1) ∧
      LeanNative.RV32Scalar.image LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes (s.regs 1) = none ∧
      LeanNative.RV32Leaf.Loaded fetch LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes :=
  @LeanNative.Proofs.Continuity.rv32_difference_initState_nonvacuous

private theorem lock_rv32_maskedRotate_initState_nonvacuous :
    ∀ (x y : UInt32),
      let s := rv32InitState LeanNative.RV32Kernels.maskedRotatePC x y
      let fetch := LeanNative.RV32Scalar.image LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes
      s.pc = LeanNative.RV32Kernels.maskedRotatePC ∧
      s.regs 10 = x ∧
      s.regs 11 = y ∧
      LeanNative.RV32Scalar.aligned LeanNative.RV32Kernels.imageUsesRVC (s.regs 1) ∧
      LeanNative.RV32Scalar.image LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes (s.regs 1) = none ∧
      LeanNative.RV32Leaf.Loaded fetch LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes :=
  @LeanNative.Proofs.Continuity.rv32_maskedRotate_initState_nonvacuous

private theorem lock_rv32_mix_lnir_to_elf :
    ∀ (x y : UInt32) (s : LeanNative.RV32Leaf.State) (fetch : LeanNative.RV32Leaf.Fetch)
      (allowed : LeanNative.RV32Memory.Writable) (data : LeanNative.RV32Memory.Bytes),
      s.pc = LeanNative.RV32Kernels.mixPC →
      s.regs 10 = x →
      s.regs 11 = y →
      LeanNative.RV32Scalar.aligned LeanNative.RV32Kernels.imageUsesRVC (s.regs 1) →
      LeanNative.RV32Scalar.image LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes (s.regs 1) = none →
      LeanNative.RV32Leaf.Loaded fetch LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes →
      ∃ (llText : String) (llSel llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat)
        (steps : Nat) (s' : LeanNative.RV32Leaf.State) (res : UInt32),
        OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) rv32KernelsRawModule)
          (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
            (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)))
          [] ({} : Heap) rv32MixDecl.body
          (rv32I32Obs (BitVec.ofNat 64 res.toNat)) ∧
        emitModuleLLVMExtAttr?
          (LeanNative.Proofs.Continuity.selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llText ∧
        LeanNative.Backend.LLVMLower.lowerModuleChecked
          (LeanNative.Proofs.Continuity.selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llSel ∧
        parseModule llText = some llEmit ∧
        callSiteExtAttrSafe .riscv64 llSel = true ∧
        llEmit.fns.find? (·.name == "l_LeanNative_RV32Kernels_mix") = some fnEmit ∧
        (∀ k, k₀ ≤ k →
          execFn llEmit fnEmit [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec] (k + 1) =
            .returned (some (.bits .i32 res.toBitVec))) ∧
        0 < steps ∧
        LeanNative.RV32Memory.run fetch allowed steps ⟨s, data⟩ = some ⟨s', data⟩ ∧
        s'.pc = s.regs 1 ∧
        (∀ reg, LeanNative.RV32Scalar.temporary reg = false → s'.read reg = s.read reg) ∧
        (∀ index, index < steps → ∃ middle inst,
          LeanNative.RV32Memory.run fetch allowed index ⟨s, data⟩ = some ⟨middle, data⟩ ∧
          middle.pc ≠ s.regs 1 ∧
          LeanNative.RV32Leaf.fetchInst (LeanNative.RV32Scalar.image LeanNative.RV32Kernels.mixPC LeanNative.RV32Kernels.mixBytes) middle.pc = some inst ∧
          LeanNative.RV32Leaf.fetchInst fetch middle.pc = some inst) ∧
        res = s'.regs 10 ∧
        res = LeanNative.RV32Kernels.mix x y :=
  @LeanNative.Proofs.Continuity.rv32_mix_lnir_to_elf_firstExit

private theorem lock_rv32_difference_lnir_to_elf :
    ∀ (x y : UInt32) (s : LeanNative.RV32Leaf.State) (fetch : LeanNative.RV32Leaf.Fetch)
      (allowed : LeanNative.RV32Memory.Writable) (data : LeanNative.RV32Memory.Bytes),
      s.pc = LeanNative.RV32Kernels.differencePC →
      s.regs 10 = x →
      s.regs 11 = y →
      LeanNative.RV32Scalar.aligned LeanNative.RV32Kernels.imageUsesRVC (s.regs 1) →
      LeanNative.RV32Scalar.image LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes (s.regs 1) = none →
      LeanNative.RV32Leaf.Loaded fetch LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes →
      ∃ (llText : String) (llSel llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat)
        (steps : Nat) (s' : LeanNative.RV32Leaf.State) (res : UInt32),
        OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) rv32KernelsRawModule)
          (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
            (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)))
          [] ({} : Heap) rv32DifferenceDecl.body
          (rv32I32Obs (BitVec.ofNat 64 res.toNat)) ∧
        emitModuleLLVMExtAttr?
          (LeanNative.Proofs.Continuity.selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llText ∧
        LeanNative.Backend.LLVMLower.lowerModuleChecked
          (LeanNative.Proofs.Continuity.selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llSel ∧
        parseModule llText = some llEmit ∧
        callSiteExtAttrSafe .riscv64 llSel = true ∧
        llEmit.fns.find? (·.name == "l_LeanNative_RV32Kernels_difference") = some fnEmit ∧
        (∀ k, k₀ ≤ k →
          execFn llEmit fnEmit [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec] (k + 1) =
            .returned (some (.bits .i32 res.toBitVec))) ∧
        0 < steps ∧
        LeanNative.RV32Memory.run fetch allowed steps ⟨s, data⟩ = some ⟨s', data⟩ ∧
        s'.pc = s.regs 1 ∧
        (∀ reg, LeanNative.RV32Scalar.temporary reg = false → s'.read reg = s.read reg) ∧
        (∀ index, index < steps → ∃ middle inst,
          LeanNative.RV32Memory.run fetch allowed index ⟨s, data⟩ = some ⟨middle, data⟩ ∧
          middle.pc ≠ s.regs 1 ∧
          LeanNative.RV32Leaf.fetchInst (LeanNative.RV32Scalar.image LeanNative.RV32Kernels.differencePC LeanNative.RV32Kernels.differenceBytes) middle.pc = some inst ∧
          LeanNative.RV32Leaf.fetchInst fetch middle.pc = some inst) ∧
        res = s'.regs 10 ∧
        res = LeanNative.RV32Kernels.difference x y :=
  @LeanNative.Proofs.Continuity.rv32_difference_lnir_to_elf_firstExit

private theorem lock_rv32_maskedRotate_lnir_to_elf :
    ∀ (x y : UInt32) (s : LeanNative.RV32Leaf.State) (fetch : LeanNative.RV32Leaf.Fetch)
      (allowed : LeanNative.RV32Memory.Writable) (data : LeanNative.RV32Memory.Bytes),
      s.pc = LeanNative.RV32Kernels.maskedRotatePC →
      s.regs 10 = x →
      s.regs 11 = y →
      LeanNative.RV32Scalar.aligned LeanNative.RV32Kernels.imageUsesRVC (s.regs 1) →
      LeanNative.RV32Scalar.image LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes (s.regs 1) = none →
      LeanNative.RV32Leaf.Loaded fetch LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes →
      ∃ (llText : String) (llSel llEmit : LLVMModule) (fnEmit : LLVMFn) (k₀ : Nat)
        (steps : Nat) (s' : LeanNative.RV32Leaf.State) (res : UInt32),
        OmniEval (LeanNative.Proofs.Passes.ModRefines.progOf (fun _ _ _ _ => False) rv32KernelsRawModule)
          (rv32I32Env (ScalarTy.i32.clamp (BitVec.ofNat 64 x.toNat))
            (ScalarTy.i32.clamp (BitVec.ofNat 64 y.toNat)))
          [] ({} : Heap) rv32MaskedRotateDecl.body
          (rv32I32Obs (BitVec.ofNat 64 res.toNat)) ∧
        emitModuleLLVMExtAttr?
          (LeanNative.Proofs.Continuity.selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llText ∧
        LeanNative.Backend.LLVMLower.lowerModuleChecked
          (LeanNative.Proofs.Continuity.selected rv32KernelsPath rv32KernelsRawModule [] .riscv64) .riscv64 = some llSel ∧
        parseModule llText = some llEmit ∧
        callSiteExtAttrSafe .riscv64 llSel = true ∧
        llEmit.fns.find? (·.name == "l_LeanNative_RV32Kernels_maskedRotate") = some fnEmit ∧
        (∀ k, k₀ ≤ k →
          execFn llEmit fnEmit [.bits .i32 x.toBitVec, .bits .i32 y.toBitVec] (k + 1) =
            .returned (some (.bits .i32 res.toBitVec))) ∧
        0 < steps ∧
        LeanNative.RV32Memory.run fetch allowed steps ⟨s, data⟩ = some ⟨s', data⟩ ∧
        s'.pc = s.regs 1 ∧
        (∀ reg, LeanNative.RV32Scalar.temporary reg = false → s'.read reg = s.read reg) ∧
        (∀ index, index < steps → ∃ middle inst,
          LeanNative.RV32Memory.run fetch allowed index ⟨s, data⟩ = some ⟨middle, data⟩ ∧
          middle.pc ≠ s.regs 1 ∧
          LeanNative.RV32Leaf.fetchInst (LeanNative.RV32Scalar.image LeanNative.RV32Kernels.maskedRotatePC LeanNative.RV32Kernels.maskedRotateBytes) middle.pc = some inst ∧
          LeanNative.RV32Leaf.fetchInst fetch middle.pc = some inst) ∧
        res = s'.regs 10 ∧
        res = LeanNative.RV32Kernels.maskedRotate x y :=
  @LeanNative.Proofs.Continuity.rv32_maskedRotate_lnir_to_elf_firstExit

private theorem lock_rv32_difference_branch_mutant :
    ¬ LeanNative.RV32Scalar.FirstExit LeanNative.RV32Kernels.imageUsesRVC
        LeanNative.RV32Kernels.differencePC
        (LeanNative.RV32Kernels.differenceBytes.set 1 0x76)
        LeanNative.RV32Kernels.difference :=
  @LeanNative.Proofs.Continuity.rv32_difference_branch_mutant_refuted

open Lean Elab Command in
run_cmd do
  let req := [
    ``LeanNative.Proofs.Continuity.rv32_mix_initState_nonvacuous,
    ``LeanNative.Proofs.Continuity.rv32_difference_initState_nonvacuous,
    ``LeanNative.Proofs.Continuity.rv32_maskedRotate_initState_nonvacuous,
    ``LeanNative.Proofs.Continuity.rv32_mix_lnir_to_elf_firstExit,
    ``LeanNative.Proofs.Continuity.rv32_difference_lnir_to_elf_firstExit,
    ``LeanNative.Proofs.Continuity.rv32_maskedRotate_lnir_to_elf_firstExit,
    ``LeanNative.Proofs.Continuity.rv32_difference_branch_mutant_refuted
  ]
  for thm in req do
    unless LeanNative.Proofs.pureKernelTheorems.contains thm do
      throwError "[WaveT5bRV32BridgeSpecLock] {thm} missing from AxiomAudit.pureKernelTheorems"
    let axs ← liftCoreM <| Lean.collectAxioms thm
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "[WaveT5bRV32BridgeSpecLock] {thm} depends on non-pure axiom {ax}"
  logInfo "[WaveT5bRV32BridgeSpecLock] OK: live RV32Kernels ingest + IngestCert + pure-kernel LNIR0 -> LLVMAst -> RV32Scalar.FirstExit (RV32Memory.run) bridge verified"

end LeanNative.Tests.WaveT5bRV32BridgeSpecLock
