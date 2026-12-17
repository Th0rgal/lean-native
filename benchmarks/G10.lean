import LeanNative.Tests.G10DataflowAutoParSpecLock

open Lean LeanNative.Dataflow LeanNative.Tests.G10

run_cmd do
  for name in [``sumOfSquares, ``shifted, ``subtractSquares] do
    let some (.defnInfo d) := (← getEnv).find? name | throwError "missing {name}"
    for n in [0, 1, 7, 4096, 100000000, 100000003] do
      let some plan := extract d.value n | throwError "unsupported {name}"
      for cores in [1, 2, 4, 8, 16] do
        let some code := lower plan {cpuCores := cores} | throwError "cannot lower {name}"
        IO.println s!"{code},"
