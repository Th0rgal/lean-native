import LeanNative.Backend.RuntimeAbiTable

/-! `lake env lean --run scripts/h3_runtime_table.lean (--json | --emit-shim)` (H3.2-0..H3.2-MT-ST-TASKS
    + Phase 5 Lane 4 `L4-W4` top-fallback runtime shims via `LeanNative.Backend.RuntimeAbiTable`). -/

def main : List String → IO UInt32
  | ["--json"] => IO.print LeanNative.Backend.emitTableJsonLane4 *> pure 0
  | ["--emit-shim"] => IO.print LeanNative.Backend.emitShimLane4 *> pure 0
  | _ => IO.eprintln "usage: h3_runtime_table.lean (--json | --emit-shim)" *> pure 2
