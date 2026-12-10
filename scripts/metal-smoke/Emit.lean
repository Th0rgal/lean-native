import LeanNative.Metal.MapLowerProofs

open LeanNative.Metal

/-- Emit the production lowering and printer output for the map used by the CPU proof. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected output shader path")
  let some kernel := lowerMapKernel doubleLoop | throw (IO.userError "doubleLoop lowering failed")
  IO.FS.writeFile path (ppMSLModule { kernels := [kernel] })
