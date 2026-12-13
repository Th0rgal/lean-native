target datalayout = "e-m:e-p:32:32-i64:64-n32-S128"
target triple = "riscv32-unknown-unknown-elf"

define i32 @lean_native_rt_uint8_to_uint32(i8 zeroext %value) alwaysinline {
  %wide = zext i8 %value to i32
  ret i32 %wide
}

define ptr @lean_native_rt_box(i64 %index) alwaysinline {
  %offset = inttoptr i64 %index to ptr
  ret ptr %offset
}

define zeroext i8 @lean_native_rt_byte_array_fget(ptr %base, ptr %index) alwaysinline {
  %offset = ptrtoint ptr %index to i32
  %address = getelementptr i8, ptr %base, i32 %offset
  %value = load i8, ptr %address, align 1
  ret i8 %value
}

define ptr @lean_native_rt_byte_array_fset(ptr %base, ptr %index, i8 zeroext %value) alwaysinline {
  %offset = ptrtoint ptr %index to i32
  %address = getelementptr i8, ptr %base, i32 %offset
  store i8 %value, ptr %address, align 1
  ret ptr %base
}
