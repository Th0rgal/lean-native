target datalayout = "e-m:e-p:32:32-i64:64-n32-S128"
target triple = "riscv32-unknown-unknown-elf"

define ptr @lean_native_rt_uint32_to_nat(i32 %index) alwaysinline {
  %offset = inttoptr i32 %index to ptr
  ret ptr %offset
}

define void @lean_native_rt_dec(ptr %index) alwaysinline {
  ret void
}
