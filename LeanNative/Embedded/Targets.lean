namespace LeanNative.Embedded

/-- Opt-in freestanding 32-bit MCU targets (`LeanNativeEmbedded`), isolated from the hosted 64-bit CPU core. -/
inductive EmbeddedArch where
  | thumbv6m
  | thumbv7em
  | thumbv8mMain
  | riscv32imac
  deriving Repr, DecidableEq, Inhabited, BEq

namespace EmbeddedArch

def triple : EmbeddedArch → String
  | .thumbv6m     => "thumbv6m-none-eabi"
  | .thumbv7em    => "thumbv7em-none-eabi"
  | .thumbv8mMain => "thumbv8m.main-none-eabi"
  | .riscv32imac  => "riscv32imac-unknown-none-elf"

def dataLayout : EmbeddedArch → String
  | .thumbv6m | .thumbv7em | .thumbv8mMain =>
    "e-m:e-p:32:32-Fi8-i64:64-v128:64:128-a:0:32-n32-S64"
  | .riscv32imac =>
    "e-m:e-p:32:32-i64:64-n32-S128"

def pointerBits (_ : EmbeddedArch) : Nat := 32

def usizeMask (_ : EmbeddedArch) : UInt64 := 0xFFFFFFFF

end EmbeddedArch

end LeanNative.Embedded
