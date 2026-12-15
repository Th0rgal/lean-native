"""Rebuild and validate RV32 register-only crypto word primitives."""

from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile

from check_rv32_scalar import ROOT, axiom_guard, extract, fresh_source, generate, load_table, source_guard


SOURCE = 'LeanNative/Tests/RV32CryptoWords.lean'
NAMESPACE = 'LeanNative.CryptoWords'
ARITIES = dict(choose=3, majority=3, chi=3, bigSigma1=1, roundSum=5, parity=5, sumEight=8,
               smallSigma0=1, keccakTheta32=2)
# Hash deterministic RX PT_LOAD segments and extracted definitions rather than raw ELF bytes,
# avoiding host-distro `.comment` linker string differences across arm64 and x86_64 CI runners.
DIGEST = '52376127fdcffc79ae31c163985113b936da8708c4f59754c8ceab05e3940f4c'


def code_digest(snapshot, elf, names):
    """Hash executable RV32 PT_LOAD code bytes and extracted definitions."""
    extracted = extract(elf, names, 'LeanNative.Tests.RV32CryptoWords', NAMESPACE)
    segments = [seg for seg in load_table(snapshot, False) if seg[3] == 5]
    if not segments:
        raise ValueError('expected at least one RX PT_LOAD segment in RV32 word ELF')
    h = sha256()
    for offset, address, size, flags in segments:
        h.update(f'{address:#x}:{flags}:{size}:'.encode())
        h.update(snapshot[offset:offset + size])
    h.update(b'\n--extracted--\n')
    h.update(extracted.encode('utf-8'))
    return h.hexdigest(), extracted


def replay(directory, sail_path=None):
    names = list(ARITIES)
    generate(directory, names, SOURCE, NAMESPACE)
    elf = directory / 'kernels.elf'
    snapshot = elf.read_bytes()
    digest, extracted = code_digest(snapshot, elf, names)
    if digest != DIGEST:
        raise ValueError(f'unexpected RV32 word ELF {digest}')
    lean, env = fresh_source(directory, SOURCE, ROOT)
    proof = 'import LeanNative.Proofs.AxiomCone\nimport LeanNative.Proofs.RV32Words\n'
    if sail_path:
        env['LEAN_PATH'] += os.pathsep + sail_path
        proof += 'import Refinement\n'
    proof += extracted
    proof += source_guard(SOURCE, NAMESPACE, names)
    proof += f'namespace {NAMESPACE}\nopen LeanNative.RV32Words LeanNative.RV32Scalar\n'
    for name, count in ARITIES.items():
        args = ' '.join(f'(regs {index})' for index in range(10, 10 + count))
        proof += f'''
theorem {name}_validated : Validated imageUsesRVC {name}PC {name}Bytes {count} {name} := by rv32_words
theorem {name}_exit : FirstExitResult imageUsesRVC {name}PC {name}Bytes
    (fun regs => {name} {args}) := {name}_validated.firstExit
'''
        if sail_path:
            proof += f'''
theorem {name}_sail : RV32Sail.BodyResult {name}PC {name}Bytes
    (fun regs => {name} {args}) := RV32Sail.linked {name}_validated (by decide +kernel)
theorem {name}_clock : RV32Sail.ClockResult {name}PC {name}Bytes
    (fun regs => {name} {args}) := RV32Sail.linked_clock {name}_validated (by decide +kernel)
theorem {name}_return : RV32Sail.ReturnResult imageUsesRVC {name}PC {name}Bytes
    (fun regs => {name} {args}) := RV32Sail.linked_return {name}_validated (by decide +kernel) (by decide +kernel)
theorem {name}_decoded : RV32Sail.DecodedResult imageUsesRVC {name}PC {name}Bytes
    (fun regs => {name} {args}) := RV32Sail.linked_decoded {name}_validated (by decide +kernel)
      (by decide +kernel) (by intro tail; rfl)
theorem {name}_fetched : RV32Sail.FetchedResult imageUsesRVC {name}PC {name}Bytes
    (fun regs => {name} {args}) := RV32Sail.linked_fetched {name}_validated (by decide +kernel)
      (by decide +kernel) (by repeat' first | exact fun _ => rfl | refine ⟨fun _ => rfl, ?_⟩)
theorem {name}_live : RV32Sail.LiveResult imageUsesRVC {name}PC {name}Bytes
    (fun regs => {name} {args}) := {name}_fetched.live {name}_validated.witness
theorem {name}_ram : RV32Sail.RamResult imageUsesRVC {name}PC {name}Bytes
    (fun regs => {name} {args}) := {name}_fetched.ram {name}_validated.witness
theorem {name}_local_ram : RV32Sail.LocalRamResult imageUsesRVC {name}PC {name}Bytes
    (fun regs => {name} {args}) := RV32Sail.linked_local_ram {name}_validated (by decide +kernel)
      (by decide +kernel) (by repeat' first | exact fun _ => rfl | refine ⟨fun _ => rfl, ?_⟩)
theorem {name}_routed : RV32Sail.RoutedResult imageUsesRVC {name}PC {name}Bytes
    (fun regs => {name} {args}) := RV32Sail.linked_routed {name}_validated (by decide +kernel)
      (by decide +kernel) (by repeat' first | exact fun _ => rfl | refine ⟨fun _ => rfl, ?_⟩)
theorem {name}_planned : RV32Sail.ScheduledResult RV32Sail.Split.bits RV32Sail.Split.mappedWindow
    imageUsesRVC {name}PC {name}Bytes (fun regs => {name} {args}) :=
  RV32Sail.Split.linked {name}_validated (by decide +kernel) (by decide +kernel)
    (by repeat' first | exact fun _ => rfl | refine ⟨fun _ => rfl, ?_⟩)
theorem {name}_protected : RV32Sail.ScheduledResult (RV32Sail.Protected.bits (entry := 0x81ff#32))
    (RV32Sail.Protected.mappedWindow 0x81ff#32) imageUsesRVC {name}PC {name}Bytes (fun regs => {name} {args}) :=
  RV32Sail.Protected.linked 0x81ff#32 {name}_validated (by decide +kernel) (by decide +kernel)
    (by repeat' first | exact fun _ => rfl | refine ⟨fun _ => rfl, ?_⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem {name}_pma : RV32Sail.ScheduledResult RV32Sail.Attributes.bits
    (RV32Sail.Protected.mappedWindow 0x81ff#32) imageUsesRVC {name}PC {name}Bytes (fun regs => {name} {args}) :=
  RV32Sail.Attributes.linked {name}_validated (by decide +kernel) (by decide +kernel)
    (by repeat' first | exact fun _ => rfl | refine ⟨fun _ => rfl, ?_⟩)
    (by decide +kernel) (by decide +kernel)
theorem {name}_checked (device : LeanRV32D.Functions.SingleChunk.IORead) :
    RV32Sail.ScheduledResult (RV32Sail.Checked.bits device) (RV32Sail.Protected.mappedWindow 0x81ff#32)
      imageUsesRVC {name}PC {name}Bytes (fun regs => {name} {args}) :=
  RV32Sail.Checked.linked {name}_validated (by decide +kernel) (by decide +kernel)
    (by repeat' first | exact fun _ => rfl | refine ⟨fun _ => rfl, ?_⟩)
    (by decide +kernel) (by decide +kernel) device
theorem {name}_mem_read (device : LeanRV32D.Functions.SingleChunk.IORead) :
    RV32Sail.ScheduledResult (RV32Sail.MemoryRead.bits device) (RV32Sail.Protected.mappedWindow 0x81ff#32)
      imageUsesRVC {name}PC {name}Bytes (fun regs => {name} {args}) :=
  RV32Sail.Checked.link_reader _ (RV32Sail.MemoryRead.bits_eq device) {name}_validated
    (by decide +kernel) (by decide +kernel)
    (by repeat' first | exact fun _ => rfl | refine ⟨fun _ => rfl, ?_⟩)
    (by decide +kernel) (by decide +kernel)
open LeanRV32D.Functions.BareFetch in
theorem {name}_bare (walk : Walk) (guest : Guest) (fault : Fault) (device : RV32Sail.Bare.Device)
    (start : BitVec 32 → BitVec 32) : RV32Sail.ScheduledResult (RV32Sail.Bare.bits walk guest fault device start)
      RV32Sail.Bare.window imageUsesRVC {name}PC {name}Bytes (fun regs => {name} {args}) :=
  RV32Sail.Bare.linked {name}_validated (by decide +kernel) (by decide +kernel)
    (by repeat' first | exact fun _ => rfl | refine ⟨fun _ => rfl, ?_⟩)
    (by decide +kernel) (by decide +kernel) walk guest fault device start
theorem {name}_execution : RV32Sail.Bare.Execution {name}PC {name}Bytes (fun regs => {name} {args}) :=
  RV32Sail.Bare.execution {name}_validated (by decide +kernel) (by decide +kernel)
    (by repeat' first | exact fun _ => rfl | refine ⟨fun _ => rfl, ?_⟩)
    (by decide +kernel) (by decide +kernel)
theorem {name}_dual : RV32Sail.Bare.DualExecution {name}PC {name}Bytes (fun regs => {name} {args}) :=
  {name}_execution.dual (by rv32_sail_listing)
open RV32Sail.Bare in
theorem {name}_fetch_trace : ImageTraces {name}PC {name}Bytes := by
  refine ⟨by decide +kernel, ?_⟩
  intro walk guest fault device exception external
  repeat' first
    | exact True.intro
    | refine ⟨wideTrace walk guest fault device exception external fixtureConfig _ _ _
        (by unfold RV32Sail.Protected.Inside; decide +kernel) rfl rfl rfl
        (by rw [RV32Sail.read_word]; rfl) rfl, ?_⟩
'''
    proof += '''
def wrongBytes := sumEightBytes.set 26 0x05
def duplicated (first second third fourth fifth sixth seventh _eighth : UInt32) : UInt32 :=
  first + second + third + fourth + fifth + sixth + seventh + seventh

theorem wrong_result : Validated imageUsesRVC sumEightPC wrongBytes 8 duplicated := by rv32_words

theorem wrong_register : ¬ Validated imageUsesRVC sumEightPC wrongBytes 8 sumEight := by
  intro claimed
  let regs : RV32Leaf.Reg → UInt32 := fun reg => if reg = 17 then 1 else 0
  have same := FirstExitResult.agree claimed.firstExit wrong_result.firstExit wrong_result.witness
    regs (by unfold aligned; decide +kernel) (by decide +kernel)
  exact absurd same (by decide +kernel)

theorem trailing_bytes : inferImage chiPC (chiBytes ++ [0x67, 0x80, 0, 0]) = none := by decide +kernel

theorem excess_arity (fn : WordFn 9) : ¬ Validated imageUsesRVC sumEightPC sumEightBytes 9 fn := by
  intro claimed
  exact (by decide : ¬ (9 ≤ 8)) claimed.supported.2
'''
    if sail_path:
        proof += '''
theorem wrong_sail : ¬ RV32Sail.BodyResult sumEightPC wrongBytes
    (fun regs => invoke regs 8 10 sumEight) := by
  intro claimed
  obtain ⟨block, found, runs⟩ := claimed
  obtain ⟨actual, scanned, real⟩ := RV32Sail.linked wrong_result (by decide +kernel)
  rw [found] at scanned
  cases scanned
  let regs : RV32Leaf.Reg → UInt32 := fun reg => if reg = 17 then 1 else 0
  obtain ⟨out, bad, _, badValue, _⟩ := runs regs (fun _ => false) (fun _ => 0)
  obtain ⟨other, good, _, goodValue, _⟩ := real regs (fun _ => false) (fun _ => 0)
  have equal := congrArg (fun state => state.regs 10) (RV32Sail.Runs.deterministic bad good).2
  exact absurd (badValue.symm.trans (equal.trans goodValue)) (by decide +kernel)

theorem wrong_decoded : ¬ RV32Sail.DecodedResult imageUsesRVC sumEightPC wrongBytes
    (fun regs => invoke regs 8 10 sumEight) := by
  intro claimed
  have real := RV32Sail.linked_decoded wrong_result (by decide +kernel) (by decide +kernel)
    (by intro tail; rfl)
  let regs : RV32Leaf.Reg → UInt32 := fun reg => if reg = 17 then 1 else 0
  have same := claimed.agree real regs (by unfold aligned; decide +kernel)
  exact absurd same (by decide +kernel)

theorem wrong_fetched : ¬ RV32Sail.FetchedResult imageUsesRVC sumEightPC wrongBytes
    (fun regs => invoke regs 8 10 sumEight) := by
  intro claimed
  have real := RV32Sail.linked_fetched wrong_result (by decide +kernel) (by decide +kernel)
    (by repeat' first | exact fun _ => rfl | refine ⟨fun _ => rfl, ?_⟩)
  let regs : RV32Leaf.Reg → UInt32 := fun reg => if reg = 17 then 1 else 0
  have same := claimed.agree real wrong_result.witness regs (by unfold aligned; decide +kernel)
  exact absurd same (by decide +kernel)

theorem wrong_execution : ¬ RV32Sail.Bare.Execution sumEightPC wrongBytes
    (fun regs => invoke regs 8 10 sumEight) := by
  intro claimed
  have real := RV32Sail.Bare.execution wrong_result (by decide +kernel) (by decide +kernel)
    (by repeat' first | exact fun _ => rfl | refine ⟨fun _ => rfl, ?_⟩)
    (by decide +kernel) (by decide +kernel)
  let regs : RV32Leaf.Reg → UInt32 := fun reg => if reg = 17 then 1 else 0
  have same := claimed.agree real regs (by unfold aligned; decide +kernel)
  exact absurd same (by decide +kernel)

theorem unsupported_addi : RV32Sail.covers 0 [0x13, 0x05, 0x15, 0, 0x67, 0x80, 0, 0] = false := by
  decide +kernel
'''
    proof += f'end {NAMESPACE}\n'
    roots = [f'{name}_{suffix}' for name in names for suffix in ('validated', 'exit')]
    if sail_path:
        roots.extend(f'{name}_sail' for name in names)
        roots.extend(f'{name}_clock' for name in names)
        roots.extend(f'{name}_return' for name in names)
        roots.extend(f'{name}_decoded' for name in names)
        roots.extend(f'{name}_fetched' for name in names)
        roots.extend(f'{name}_live' for name in names)
        roots.extend(f'{name}_ram' for name in names)
        roots.extend(f'{name}_local_ram' for name in names)
        roots.extend(f'{name}_routed' for name in names)
        roots.extend(f'{name}_planned' for name in names)
        roots.extend(f'{name}_protected' for name in names)
        roots.extend(f'{name}_pma' for name in names)
        roots.extend(f'{name}_checked' for name in names)
        roots.extend(f'{name}_mem_read' for name in names)
        roots.extend(f'{name}_bare' for name in names)
        roots.extend(f'{name}_fetch_trace' for name in names)
        roots.extend(f'{name}_execution' for name in names)
        roots.extend(f'{name}_dual' for name in names)
        roots.extend(['wrong_sail', 'wrong_decoded', 'wrong_fetched', 'wrong_execution', 'unsupported_addi'])
    roots.extend(['wrong_result', 'wrong_register', 'trailing_bytes', 'excess_arity'])
    proof += axiom_guard(f'{NAMESPACE}.{root}' for root in roots)
    if sail_path:
        proof += '''
  let patched := [``LeanRV32D.Functions.legalize_trigger_privilege_modes, ``LeanRV32D.Functions.match_mcontrol6]
  let reached := LeanNative.Proofs.coneViolations (← getEnv) (fun info =>
    if patched.any (·.isPrefixOf info.name) then some "patched trigger" else none) 1000000 roots {} []
  unless reached.isEmpty do
    throwError "fixture trigger dependency: {LeanNative.Proofs.renderConeViolations reached}"
'''
    subprocess.run([*lean, '--stdin'], input=proof, text=True, cwd=ROOT, env=env, check=True)
    if elf.read_bytes() != snapshot:
        raise ValueError('ELF changed during proof generation')
    print(f'Validated {len(names)} word functions: {digest}')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as scratch:
        replay(Path(scratch))
