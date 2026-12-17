#!/usr/bin/env python3
"""Cross-check the SPIR-V opcode and enum tables in `LeanNative/SPIRV/Syntax.lean`
against the offline pinned Khronos `spirv.core.grammar.json` projection.

The projection lives in the repository at
`verification/spirv-grammar/spirv.core.grammar.pins.json` and was generated from
SPIRV-Headers commit `ce4f29cd5a7b810166292fcf2bb0f7fb9918c60e`
(`include/spirv/unified1/spirv.core.grammar.json`, 899 instructions, MIT; license
notice in `verification/spirv-grammar/NOTICE`). The checker therefore runs 100 %
offline in GitHub Actions. When an upstream `SPIRV-Headers` grammar file is supplied
via `--upstream-json` or `SPIRV_UPSTREAM_GRAMMAR_JSON`,
its SHA-256 is also verified against the pin's `upstream_sha256`.

Usage:
  check_spirv_grammar_sync.py [--grammar PATH] [--upstream-json PATH] [--self-test]

`--self-test` runs the parser/checker against an in-memory grammar and an embedded
mutation suite, proving the checker detects wrong opcode numbers, unknown opcodes,
and wrong / unknown enumerant values.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
SYNTAX = REPO / "LeanNative" / "SPIRV" / "Syntax.lean"
DEFAULT_GRAMMAR = REPO / "verification" / "spirv-grammar" / "spirv.core.grammar.pins.json"
EXPECTED_REV = "ce4f29cd5a7b810166292fcf2bb0f7fb9918c60e"
EXPECTED_INSTRUCTION_COUNT = 899
UPSTREAM_GRAMMAR_ENV = os.environ.get("SPIRV_UPSTREAM_GRAMMAR_JSON", "")

# Grammar enumerant names that differ from the Lean constructor name by rule, not by typo.
# The Lean constructor name is the first element; the grammar enumerant is the second.
CONSTRUCTOR_TO_ENUMERANT = {
    "private_": "Private",
    "openCl": "OpenCL",
    "glsl450": "GLSL450",
    "glCompute": "GLCompute",
    "numWorkgroups": "NumWorkgroups",
    "workgroupId": "WorkgroupId",
    "localInvocationId": "LocalInvocationId",
    "globalInvocationId": "GlobalInvocationId",
    "storageBuffer": "StorageBuffer",
    "input": "Input",
    "shader": "Shader",
    "kernel": "Kernel",
    "int8": "Int8",
    "int16": "Int16",
    "int64": "Int64",
    "block": "Block",
    "builtIn": "BuiltIn",
    "dontInline": "DontInline",
    "acquireRelease": "AcquireRelease",
    "aligned": "Aligned",
    "volatile": "Volatile",
    "localSize": "LocalSize",
}

# The Lean enum name -> grammar operand-kind name, plus which constructors are pseudo
# zero values that have no enumerant name (e.g. `FunctionControl.none` = 0).
ENUM_KINDS = {
    "AddressingModel": "AddressingModel",
    "MemoryModel": "MemoryModel",
    "ExecutionModel": "ExecutionModel",
    "ExecutionMode": "ExecutionMode",
    "BuiltIn": "BuiltIn",
    "StorageClass": "StorageClass",
    "Capability": "Capability",
    "Decoration": "Decoration",
    "FunctionControl": "FunctionControl",
    "MemorySemantics": "MemorySemantics",
    "MemoryAccess": "MemoryAccess",
}

# Lean constructors that stand for the grammar's zero-valued `None`/`Relaxed` enumerant.
ZERO_CONSTRUCTORS = {
    "FunctionControl": {"none": "None"},
    "MemoryAccess": {"none": "None"},
    "MemorySemantics": {"relaxed": "Relaxed"},
}


class SyncError(Exception):
    pass


def _lean_to_grammar_enumerant(ctor: str) -> str:
    return CONSTRUCTOR_TO_ENUMERANT.get(ctor, ctor[0].upper() + ctor[1:])


def parse_lean_opcodes(text: str) -> dict[str, int]:
    """Parse `SPIRVOpcode.word` (`| .opFoo => N` arms) from Syntax.lean."""
    m = re.search(r"def SPIRVOpcode\.word\b[^\n]*\n((?:  \| .*\n)+)", text)
    if not m:
        raise SyncError("could not locate `def SPIRVOpcode.word` in Syntax.lean")
    arms = re.findall(r"^\s*\|\s*\.(op[A-Za-z0-9_]+)\s*=>\s*(\d+)\s*$", m.group(1), flags=re.M)
    if not arms:
        raise SyncError("no opcode arms parsed from `SPIRVOpcode.word`")
    return {name: int(value) for name, value in arms}


def parse_lean_enum(text: str, lean_enum: str) -> dict[str, int]:
    """Parse `<Enum>.code` arms (`| .ctor => N` or `| .ctor _ _ _ => N`)."""
    m = re.search(rf"def {re.escape(lean_enum)}\.code\b[^\n]*\n((?:  \| .*\n)+)", text)
    if not m:
        raise SyncError(f"could not locate `def {lean_enum}.code` in Syntax.lean")
    arms = re.findall(
        r"^\s*\|\s*\.([A-Za-z_][A-Za-z0-9_]*)((?: [A-Za-z_][A-Za-z0-9_]*)*)\s*=>\s*(\d+)\s*$",
        m.group(1),
        flags=re.M,
    )
    if not arms:
        raise SyncError(f"no arms parsed from `{lean_enum}.code`")
    return {ctor: int(value) for ctor, _args, value in arms}


def grammar_opcodes(grammar: dict) -> dict[str, int]:
    return {instr["opname"]: int(instr["opcode"]) for instr in grammar["instructions"]}


def grammar_enumerants(grammar: dict) -> dict[str, dict[str, int]]:
    out: dict[str, dict[str, int]] = {}
    for kind in grammar["operand_kinds"]:
        enumerants: dict[str, int] = {}
        for e in kind.get("enumerants", []):
            raw = e["value"]
            value = int(raw, 0) if isinstance(raw, str) else int(raw)
            enumerants[e["enumerant"]] = value
        out[kind["kind"]] = enumerants
    return out


def check(text: str, grammar: dict, enum_kinds: dict[str, str] | None = None) -> list[str]:
    errors: list[str] = []
    grammar_ops = grammar_opcodes(grammar)
    grammar_enums = grammar_enumerants(grammar)

    for lean_name, value in sorted(parse_lean_opcodes(text).items()):
        opname = "Op" + lean_name[2:]
        if opname not in grammar_ops:
            errors.append(f"opcode `{lean_name}`: `{opname}` is not in the grammar")
        elif grammar_ops[opname] != value:
            errors.append(
                f"opcode `{lean_name}` = {value}, grammar `{opname}` = {grammar_ops[opname]}"
            )

    for lean_enum, grammar_kind in (ENUM_KINDS if enum_kinds is None else enum_kinds).items():
        enumerants = grammar_enums.get(grammar_kind)
        if enumerants is None:
            errors.append(f"enum `{lean_enum}`: grammar has no operand kind `{grammar_kind}`")
            continue
        for ctor, value in sorted(parse_lean_enum(text, lean_enum).items()):
            zero = ZERO_CONSTRUCTORS.get(lean_enum, {}).get(ctor)
            if zero is not None:
                if zero not in enumerants:
                    errors.append(f"enum `{lean_enum}.{ctor}`: zero enumerant `{zero}` not in grammar")
                elif enumerants[zero] != value:
                    errors.append(
                        f"enum `{lean_enum}.{ctor}` = {value}, grammar `{grammar_kind}.{zero}` = "
                        f"{enumerants[zero]}"
                    )
                continue
            enumerant = _lean_to_grammar_enumerant(ctor)
            if enumerant not in enumerants:
                errors.append(
                    f"enum `{lean_enum}.{ctor}`: `{grammar_kind}.{enumerant}` is not in the grammar"
                )
            elif enumerants[enumerant] != value:
                errors.append(
                    f"enum `{lean_enum}.{ctor}` = {value}, grammar `{grammar_kind}.{enumerant}` = "
                    f"{enumerants[enumerant]}"
                )
    return errors


def verify_pins(grammar: dict, check_local: bool = True) -> None:
    """Assert the offline pin metadata and, if the upstream checkout is present, its SHA-256."""
    rev = grammar.get("spirv_headers_rev")
    if rev != EXPECTED_REV:
        raise SyncError(f"spirv_headers_rev is {rev!r}, expected {EXPECTED_REV!r}")
    instructions = grammar.get("instructions")
    if not isinstance(instructions, list) or len(instructions) != EXPECTED_INSTRUCTION_COUNT:
        got = len(instructions) if isinstance(instructions, list) else None
        raise SyncError(
            f"instructions has {got} entries, expected {EXPECTED_INSTRUCTION_COUNT}"
        )
    if grammar.get("instruction_count") != EXPECTED_INSTRUCTION_COUNT:
        raise SyncError(
            f"instruction_count is {grammar.get('instruction_count')!r}, "
            f"expected {EXPECTED_INSTRUCTION_COUNT}"
        )
    digest = grammar.get("upstream_sha256")
    if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
        raise SyncError("upstream_sha256 is missing or not a 64-hex digest")
    if check_local and UPSTREAM_GRAMMAR_ENV:
        upstream_path = pathlib.Path(UPSTREAM_GRAMMAR_ENV)
        if upstream_path.is_file():
            actual = hashlib.sha256(upstream_path.read_bytes()).hexdigest()
            if actual != digest:
                raise SyncError(
                    f"upstream grammar sha256 {actual} != pinned upstream_sha256 {digest}"
                )


def run_sync(grammar_path: pathlib.Path) -> list[str]:
    if not grammar_path.is_file():
        raise SyncError(f"grammar not found at {grammar_path}")
    grammar = json.loads(grammar_path.read_text())
    verify_pins(grammar)
    return check(SYNTAX.read_text(), grammar)


def self_test() -> None:
    """Check the checker against a synthetic grammar and deliberate mutations."""
    grammar = {
        "instructions": [
            {"opname": "OpNop", "opcode": 0},
            {"opname": "OpCapability", "opcode": 17},
            {"opname": "OpExtension", "opcode": 10},
            {"opname": "OpMemoryModel", "opcode": 14},
        ],
        "operand_kinds": [
            {
                "kind": "StorageClass",
                "category": "ValueEnum",
                "enumerants": [
                    {"enumerant": "Uniform", "value": 2},
                    {"enumerant": "Private", "value": 6},
                    {"enumerant": "StorageBuffer", "value": 12},
                ],
            },
            {
                "kind": "FunctionControl",
                "category": "BitEnum",
                "enumerants": [
                    {"enumerant": "None", "value": "0x0000"},
                ],
            },
        ],
    }
    good = (
        "def SPIRVOpcode.word : SPIRVOpcode → UInt32\n"
        "  | .opCapability => 17\n"
        "  | .opExtension => 10\n"
        "  | .opMemoryModel => 14\n"
        "\n"
        "def StorageClass.code : StorageClass → UInt32\n"
        "  | .uniform => 2\n"
        "  | .private_ => 6\n"
        "  | .storageBuffer => 12\n"
        "\n"
        "def FunctionControl.code : FunctionControl → UInt32\n"
        "  | .none => 0\n"
    )
    sub = {"StorageClass": "StorageClass", "FunctionControl": "FunctionControl"}
    if check(good, grammar, sub):
        raise SyncError("self-test: well-formed synthetic input was rejected")

    # Wrong opcode number.
    bad_opcode = good.replace("| .opExtension => 10", "| .opExtension => 11")
    if not any("OpExtension" in e for e in check(bad_opcode, grammar, sub)):
        raise SyncError("self-test: wrong opcode number was not detected")

    # Unknown opcode.
    bad_unknown = good.replace("| .opMemoryModel => 14", "| .opBogus => 14")
    if not any("OpBogus" in e for e in check(bad_unknown, grammar, sub)):
        raise SyncError("self-test: unknown opcode was not detected")

    # Wrong enumerant value.
    bad_enum = good.replace("| .private_ => 6", "| .private_ => 7")
    if not any("StorageClass.private_" in e for e in check(bad_enum, grammar, sub)):
        raise SyncError("self-test: wrong enumerant value was not detected")

    # Unknown enumerant name.
    bad_name = good.replace("| .storageBuffer => 12", "| .bogusBuffer => 12")
    if not any("StorageClass.bogusBuffer" in e for e in check(bad_name, grammar, sub)):
        raise SyncError("self-test: unknown enumerant name was not detected")

    # Zero-valued bitmask enumerant check.
    bad_zero = good.replace("| .none => 0", "| .none => 1")
    if not any("FunctionControl.none" in e for e in check(bad_zero, grammar, sub)):
        raise SyncError("self-test: wrong zero enumerant was not detected")

    # StorageClass.input (value 1) sync check.
    with_input = good.replace(
        "| .uniform => 2\n", "| .input => 1\n  | .uniform => 2\n"
    )
    grammar["operand_kinds"][0]["enumerants"].append({"enumerant": "Input", "value": 1})
    if check(with_input, grammar, sub):
        raise SyncError("self-test: well-formed StorageClass.input was rejected")
    bad_input = with_input.replace("| .input => 1", "| .input => 2")
    if not any("StorageClass.input" in e for e in check(bad_input, grammar, sub)):
        raise SyncError("self-test: wrong StorageClass.input value was not detected")

    # Pin metadata verification: good metadata passes, bad rev/count/digest fail.
    pins = {
        "spirv_headers_rev": EXPECTED_REV,
        "upstream_sha256": "0" * 64,
        "instruction_count": EXPECTED_INSTRUCTION_COUNT,
        "instructions": [{"opname": f"OpX{i}", "opcode": i} for i in range(EXPECTED_INSTRUCTION_COUNT)],
        "operand_kinds": [],
    }
    verify_pins(pins, check_local=False)
    for field, bad_value in (
        ("spirv_headers_rev", "0" * 40),
        ("instruction_count", EXPECTED_INSTRUCTION_COUNT - 1),
        ("instructions", pins["instructions"][:-1]),
        ("upstream_sha256", "not-a-digest"),
    ):
        bad_pins = dict(pins)
        bad_pins[field] = bad_value
        try:
            verify_pins(bad_pins, check_local=False)
        except SyncError:
            pass
        else:
            raise SyncError(f"self-test: bad pin field {field!r} was not rejected")

    print("[check_spirv_grammar_sync] self-test PASS")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grammar", type=pathlib.Path, default=DEFAULT_GRAMMAR)
    parser.add_argument("--upstream-json", default=None, help="optional upstream spirv.core.grammar.json path")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.upstream_json:
        global UPSTREAM_GRAMMAR_ENV
        UPSTREAM_GRAMMAR_ENV = args.upstream_json

    if args.self_test:
        try:
            self_test()
        except SyncError as exc:
            print(f"[check_spirv_grammar_sync] self-test FAIL: {exc}", file=sys.stderr)
            return 1

    try:
        errors = run_sync(args.grammar)
    except SyncError as exc:
        print(f"[check_spirv_grammar_sync] FAIL: {exc}", file=sys.stderr)
        return 1

    if errors:
        for err in errors:
            print(f"[check_spirv_grammar_sync] MISMATCH: {err}", file=sys.stderr)
        return 1

    opcodes = parse_lean_opcodes(SYNTAX.read_text())
    enum_count = sum(len(parse_lean_enum(SYNTAX.read_text(), e)) for e in ENUM_KINDS)
    print(
        f"[check_spirv_grammar_sync] PASS: {len(opcodes)} opcodes and {enum_count} enum "
        f"constructors match {args.grammar}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
