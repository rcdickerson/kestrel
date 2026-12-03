void main(int l_a, int l_b, int r_arg0, int r_b) {
  int l_c = 0;
  while (l_a < l_b) {
    l_c = (l_c + (l_a * l_a));
    l_a = (l_a + 1);
  }
  char r_b_var0[4];
  char r_c[4];
  char r_a[4];
  struct literal_struct_0 r_call3;
  struct literal_struct_0 r_call4;
  struct literal_struct_0 r_call5;
  char r_phi6;
  char r_phi7;
  char r_phi8;
  (*((unsigned int*)(&r_a))) = r_arg0;
  (*((unsigned int*)(&r_b_var0))) = r_b;
  (*((unsigned int*)(&r_c))) = 0;
  int r_break_flag0 = 0;
  while (1 && (!r_break_flag0)) {
    r_phi8 = 0;
    r_phi7 = 0;
    r_phi6 = 1;
    if (((int)(*((unsigned int*)(&r_a)))) >= ((int)r_b)) {
      r_break_flag0 = 1;
    } else {
      r_call3 = llvm_smul_with_overflow_i32(*((unsigned int*)(&r_a)), *((unsigned int*)(&r_a)));
      r_phi8 = 0;
      r_phi7 = 1;
      r_phi6 = 0;
    }
    if (!r_break_flag0) {
      if ((((int)(*((unsigned int*)(&r_a)))) < ((int)r_b)) && r_call3.field1) {
        r_break_flag0 = 1;
      }
      if (!r_break_flag0) {
        if ((((int)(*((unsigned int*)(&r_a)))) < ((int)r_b)) && (!r_call3.field1)) {
          r_call4 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_c)), r_call3.field0);
          r_phi8 = 1;
          r_phi7 = 0;
          r_phi6 = 0;
        }
        if (((((int)(*((unsigned int*)(&r_a)))) < ((int)r_b)) && (!r_call3.field1)) && r_call4.field1) {
          r_break_flag0 = 1;
        }
        if (!r_break_flag0) {
          if (((((int)(*((unsigned int*)(&r_a)))) < ((int)r_b)) && (!r_call4.field1)) && (!r_call3.field1)) {
            (*((unsigned int*)(&r_c))) = r_call4.field0;
            r_call5 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_a)), 1);
            r_phi8 = 0;
            r_phi7 = 0;
            r_phi6 = 0;
          }
          if ((((((int)(*((unsigned int*)(&r_a)))) < ((int)r_b)) && (!r_call4.field1)) && (!r_call3.field1)) && r_call5.field1) {
            r_break_flag0 = 1;
          }
          if (!r_break_flag0) {
            if ((((((int)(*((unsigned int*)(&r_a)))) < ((int)r_b)) && (!r_call4.field1)) && (!r_call3.field1)) && (!r_call5.field1)) {
              (*((unsigned int*)(&r_a))) = r_call5.field0;
            }
          }
        }
      }
    }
  }
  if ((((!r_phi6) && (!r_phi7)) && (((r_call3.field1 || r_call4.field1) || (((int)(*((unsigned int*)(&r_a)))) >= ((int)r_b))) || r_call5.field1)) && (!r_phi8)) {
  }
  if ((((!r_phi6) && (!r_phi7)) && (((r_call3.field1 || r_call4.field1) || (((int)(*((unsigned int*)(&r_a)))) >= ((int)r_b))) || r_call5.field1)) && r_phi8) {
  }
  if (((!r_phi6) && r_phi7) && (((r_call3.field1 || r_call4.field1) || (((int)(*((unsigned int*)(&r_a)))) >= ((int)r_b))) || r_call5.field1)) {
  }
  if (r_phi6 && (((r_call3.field1 || r_call4.field1) || (((int)(*((unsigned int*)(&r_a)))) >= ((int)r_b))) || r_call5.field1)) {
  }
}