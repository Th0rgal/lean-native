; From LeanNative/AMDGPU/fixtures (reproduced with llc-18, Ubuntu LLVM 18.1.3):
; llc-18 -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1036 -filetype=obj k.ll -o gfx1036.hsaco
;   sha256 71df3f9848d82f10706f8cea5a61ba59214207776a2832084b57c8a2fdbe980b (2896 bytes)
; llc-18 -mtriple=amdgcn-amd-amdhsa -mcpu=gfx942 -filetype=obj k.ll -o gfx942.hsaco
;   sha256 7871139ff25ea40cdad1a0cba41454c2a1569c7c8bd88a97dd559b9e8f4ec87a (3704 bytes)
target triple = "amdgcn-amd-amdhsa"

declare i32 @llvm.amdgcn.workitem.id.x()
declare void @llvm.amdgcn.s.barrier()

define amdgpu_kernel void @vec_add_i32(ptr addrspace(1) %a, ptr addrspace(1) %b, ptr addrspace(1) %c, i32 %n) {
entry:
  %tid = call i32 @llvm.amdgcn.workitem.id.x()
  %tid64 = zext i32 %tid to i64
  %pa = getelementptr i32, ptr addrspace(1) %a, i64 %tid64
  %pb = getelementptr i32, ptr addrspace(1) %b, i64 %tid64
  %pc = getelementptr i32, ptr addrspace(1) %c, i64 %tid64
  %va = load i32, ptr addrspace(1) %pa, align 4
  %vb = load i32, ptr addrspace(1) %pb, align 4
  %s = add i32 %va, %vb
  store i32 %s, ptr addrspace(1) %pc, align 4
  ret void
}

define amdgpu_kernel void @lds_barrier_i32(ptr addrspace(1) %in, ptr addrspace(1) %out) {
entry:
  %tid = call i32 @llvm.amdgcn.workitem.id.x()
  %tid64 = zext i32 %tid to i64
  %src = getelementptr i32, ptr addrspace(1) %in, i64 %tid64
  %dst = getelementptr i32, ptr addrspace(1) %out, i64 %tid64
  %value = load i32, ptr addrspace(1) %src, align 4
  %offset = shl i32 %tid, 2
  %slot = inttoptr i32 %offset to ptr addrspace(3)
  store i32 %value, ptr addrspace(3) %slot, align 4
  call void @llvm.amdgcn.s.barrier()
  %rev = sub i32 15, %tid
  %other = shl i32 %rev, 2
  %peer = inttoptr i32 %other to ptr addrspace(3)
  %result = load i32, ptr addrspace(3) %peer, align 4
  store i32 %result, ptr addrspace(1) %dst, align 4
  ret void
}
