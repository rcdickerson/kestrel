void main(int l_n, int r_n) {
  int l_sum = 0;
  int l_i = 1;
  while (l_i <= l_n) {
    l_sum = (l_sum + l_i);
    l_i = (l_i + 1);
  }
  char r_n_var0[4];
  char r_i[4];
  char r_sum[4];
  struct literal_struct_0 r_call3;
  struct literal_struct_0 r_call4;
  char r_phi5;
  char r_phi6;
  (*((unsigned int*)(&r_n_var0))) = r_n;
  (*((unsigned int*)(&r_sum))) = 0;
  (*((unsigned int*)(&r_i))) = 1;
  int r_break_flag0 = 0;
  while (1 && (!r_break_flag0)) {
    r_phi6 = 0;
    r_phi5 = 1;
    if (((int)(*((unsigned int*)(&r_i)))) > ((int)r_n)) {
      r_break_flag0 = 1;
    } else {
      r_call3 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_sum)), *((unsigned int*)(&r_i)));
      r_phi6 = 1;
      r_phi5 = 0;
    }
    if (!r_break_flag0) {
      if ((((int)(*((unsigned int*)(&r_i)))) <= ((int)r_n)) && r_call3.field1) {
        r_break_flag0 = 1;
      }
      if (!r_break_flag0) {
        if ((((int)(*((unsigned int*)(&r_i)))) <= ((int)r_n)) && (!r_call3.field1)) {
          (*((unsigned int*)(&r_sum))) = r_call3.field0;
          r_call4 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_i)), 1);
          r_phi6 = 0;
          r_phi5 = 0;
        }
        if (((((int)(*((unsigned int*)(&r_i)))) <= ((int)r_n)) && (!r_call3.field1)) && r_call4.field1) {
          r_break_flag0 = 1;
        }
        if (!r_break_flag0) {
          if (((((int)(*((unsigned int*)(&r_i)))) <= ((int)r_n)) && (!r_call4.field1)) && (!r_call3.field1)) {
            (*((unsigned int*)(&r_i))) = r_call4.field0;
          }
        }
      }
    }
  }
  if (((!r_phi6) && (!r_phi5)) && ((r_call3.field1 || r_call4.field1) || (((int)(*((unsigned int*)(&r_i)))) > ((int)r_n)))) {
  }
  if (((!r_phi5) && ((r_call3.field1 || r_call4.field1) || (((int)(*((unsigned int*)(&r_i)))) > ((int)r_n)))) && r_phi6) {
  }
  if (((r_call3.field1 || r_call4.field1) || (((int)(*((unsigned int*)(&r_i)))) > ((int)r_n))) && r_phi5) {
  }
}