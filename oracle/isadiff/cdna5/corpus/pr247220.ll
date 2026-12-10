; #247220 V5 inputs: the uniform permlane fold as functions with inreg (uniform) arguments.
declare i32 @llvm.amdgcn.permlane16.i32(i32, i32, i32, i32, i1, i1)
declare i32 @llvm.amdgcn.permlanex16.i32(i32, i32, i32, i32, i1, i1)

define i32 @permlane16_uniform(i32 inreg %src0, i32 inreg %src1, i32 inreg %src2) {
  %v = call i32 @llvm.amdgcn.permlane16.i32(i32 %src0, i32 %src0, i32 %src1, i32 %src2, i1 false, i1 false)
  ret i32 %v
}

define i32 @permlanex16_uniform(i32 inreg %src0, i32 inreg %src1, i32 inreg %src2) {
  %v = call i32 @llvm.amdgcn.permlanex16.i32(i32 %src0, i32 %src0, i32 %src1, i32 %src2, i1 false, i1 false)
  ret i32 %v
}
