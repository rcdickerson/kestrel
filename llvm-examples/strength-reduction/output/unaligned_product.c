void main(int l_B, int l_C, int l_N, int l_x, int r_B, int r_C, int r_N, int r_arg3) {
  int l_i = 0;
  int l_j = 0;
  while (l_i < l_N) {
    l_j = ((l_i * l_B) + l_C);
    l_x = (l_x + l_j);
    l_i = (l_i + 1);
  }
  char r_N_var0[4];
  char r_C_var1[4];
  char r_B_var2[4];
  char r_j[4];
  char r_i[4];
  char r_x[4];
  struct literal_struct_0 r_call6;
  struct literal_struct_0 r_call7;
  struct literal_struct_0 r_call8;
  char r_phi9;
  char r_phi10;
  char r_phi11;
  (*((unsigned int*)(&r_x))) = r_arg3;
  (*((unsigned int*)(&r_B_var2))) = r_B;
  (*((unsigned int*)(&r_C_var1))) = r_C;
  (*((unsigned int*)(&r_N_var0))) = r_N;
  (*((unsigned int*)(&r_i))) = 0;
  (*((unsigned int*)(&r_j))) = r_C;
  int r_break_flag0 = 0;
  while (1 && (!r_break_flag0)) {
    r_phi11 = 0;
    r_phi10 = 0;
    r_phi9 = 1;
    if (((int)(*((unsigned int*)(&r_i)))) >= ((int)r_N)) {
      r_break_flag0 = 1;
    } else {
      r_call6 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_x)), *((unsigned int*)(&r_j)));
      r_phi11 = 0;
      r_phi10 = 1;
      r_phi9 = 0;
    }
    if (!r_break_flag0) {
      if ((((int)(*((unsigned int*)(&r_i)))) < ((int)r_N)) && r_call6.field1) {
        r_break_flag0 = 1;
      }
      if (!r_break_flag0) {
        if ((((int)(*((unsigned int*)(&r_i)))) < ((int)r_N)) && (!r_call6.field1)) {
          (*((unsigned int*)(&r_x))) = r_call6.field0;
          r_call7 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_j)), r_B);
          r_phi11 = 1;
          r_phi10 = 0;
          r_phi9 = 0;
        }
        if (((((int)(*((unsigned int*)(&r_i)))) < ((int)r_N)) && (!r_call6.field1)) && r_call7.field1) {
          r_break_flag0 = 1;
        }
        if (!r_break_flag0) {
          if (((((int)(*((unsigned int*)(&r_i)))) < ((int)r_N)) && (!r_call7.field1)) && (!r_call6.field1)) {
            (*((unsigned int*)(&r_j))) = r_call7.field0;
            r_call8 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_i)), 1);
            r_phi11 = 0;
            r_phi10 = 0;
            r_phi9 = 0;
          }
          if ((((((int)(*((unsigned int*)(&r_i)))) < ((int)r_N)) && (!r_call7.field1)) && (!r_call6.field1)) && r_call8.field1) {
            r_break_flag0 = 1;
          }
          if (!r_break_flag0) {
            if ((((((int)(*((unsigned int*)(&r_i)))) < ((int)r_N)) && (!r_call7.field1)) && (!r_call6.field1)) && (!r_call8.field1)) {
              (*((unsigned int*)(&r_i))) = r_call8.field0;
            }
          }
        }
      }
    }
  }
  if ((((!r_phi9) && (!r_phi10)) && (!r_phi11)) && (((r_call6.field1 || r_call7.field1) || (((int)(*((unsigned int*)(&r_i)))) >= ((int)r_N))) || r_call8.field1)) {
  }
  if ((((!r_phi9) && (!r_phi10)) && r_phi11) && (((r_call6.field1 || r_call7.field1) || (((int)(*((unsigned int*)(&r_i)))) >= ((int)r_N))) || r_call8.field1)) {
  }
  if ((r_phi10 && (!r_phi9)) && (((r_call6.field1 || r_call7.field1) || (((int)(*((unsigned int*)(&r_i)))) >= ((int)r_N))) || r_call8.field1)) {
  }
  if (r_phi9 && (((r_call6.field1 || r_call7.field1) || (((int)(*((unsigned int*)(&r_i)))) >= ((int)r_N))) || (!((r_call6.field1 || (!r_call8.field1)) || r_call7.field1)))) {
  }
}