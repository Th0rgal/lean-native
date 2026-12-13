target datalayout = "e-m:e-p:32:32-i64:64-n32-S128"
target triple = "riscv32-unknown-unknown-elf"

@arena = global [65536 x i8] zeroinitializer, section ".arena", align 16
declare void @llvm.trap() cold noreturn nounwind

define internal ptr @checked(ptr %base, i64 %index) alwaysinline {
  %exact = icmp eq ptr %base, @arena
  %inside = icmp ult i64 %index, 65536
  %valid = and i1 %exact, %inside
  br i1 %valid, label %access, label %invalid
invalid:
  call void @llvm.trap()
  unreachable
access:
  %offset = trunc i64 %index to i32
  %address = getelementptr inbounds i8, ptr @arena, i32 %offset
  ret ptr %address
}

define zeroext i8 @lean_native_rt_byte_array_uget(ptr %base, i64 %index) alwaysinline {
  %address = call ptr @checked(ptr %base, i64 %index)
  %value = load i8, ptr %address, align 1
  ret i8 %value
}

define ptr @lean_native_rt_byte_array_uset(ptr %base, i64 %index, i8 zeroext %value) alwaysinline {
  %address = call ptr @checked(ptr %base, i64 %index)
  store i8 %value, ptr %address, align 1
  ret ptr %base
}

define ptr @lean_native_rt_box(i64 %value) alwaysinline {
  %low = trunc i64 %value to i32
  %twice = shl i32 %low, 1
  %tagged = or i32 %twice, 1
  %result = inttoptr i32 %tagged to ptr
  ret ptr %result
}
