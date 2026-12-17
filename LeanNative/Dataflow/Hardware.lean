namespace LeanNative.Dataflow

structure HardwareProfile where
  cpuCores : Nat
  gpuCores : Nat := 0
  simdLanes : Nat := 1
  l1CacheBytes : Nat := 32768
  spawnOverheadNs : Nat := 50000
  elemCostNs : Nat := 1
  determinismRequired : Bool := true

end LeanNative.Dataflow
