; PR #230701: combine-and-sext-bool.ll and_anyext_bool with %x inreg (the V5 Pr230701
; reconstruction, the shape of or.ll or_sext_bool_uniform_cond).
define i32 @and_anyext_bool_uniform_cond(i32 inreg %x, i32 %y) {
  %cmp = icmp eq i32 %x, 0
  %ext = sext i1 %cmp to i32
  %bit = lshr i32 %y, 31
  %and = and i32 %ext, %bit
  ret i32 %and
}
