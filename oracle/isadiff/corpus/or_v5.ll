; PR #243196 test functions (llvm/test/CodeGen/AMDGPU/or.ll at 94ae05ac4149), without the
; amdgpu_ps functions of that file, which an amdhsa compile rejects.
define i32 @or_sext_bool_uniform_cond(i32 inreg %x, i32 %y) {
  %cmp = icmp eq i32 %x, 0
  %ext = sext i1 %cmp to i32
  %or = or i32 %ext, %y
  ret i32 %or
}

define i32 @or_sext_bool(i32 %x, i32 %y) {
  %cmp = icmp eq i32 %x, 0
  %ext = sext i1 %cmp to i32
  %or = or i32 %ext, %y
  ret i32 %or
}
