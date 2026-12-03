void main(int l_x, int r_x) {
  int l_y = 0;
  int l_z = (2 * l_x);
  int l_i = 0;
  while (l_i < l_z) {
    l_y = (l_y + l_x);
    l_i = (l_i + 1);
  }
  char r_z[4];
  char r_i[4];
  char r_y[4];
  struct literal_struct_0 r_call3;
  struct literal_struct_0 r_call4;
  struct literal_struct_0 r_call5;
  char r_phi6;
  char r_phi7;
  (*((unsigned int*)(&r_z))) = r_x;
  (*((unsigned int*)(&r_y))) = 0;
  (*((unsigned int*)(&r_i))) = 0;
  int r_break_flag0 = 0;
  while (1 && (!r_break_flag0)) {
    r_phi7 = 0;
    r_phi6 = 1;
    if (((int)(*((unsigned int*)(&r_i)))) >= ((int)r_x)) {
      r_break_flag0 = 1;
    } else {
      r_call4 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_y)), r_x);
      r_phi7 = 1;
      r_phi6 = 0;
    }
    if (!r_break_flag0) {
      if ((((int)(*((unsigned int*)(&r_i)))) < ((int)r_x)) && r_call4.field1) {
        r_break_flag0 = 1;
      }
      if (!r_break_flag0) {
        if ((((int)(*((unsigned int*)(&r_i)))) < ((int)r_x)) && (!r_call4.field1)) {
          (*((unsigned int*)(&r_y))) = r_call4.field0;
          r_call5 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_i)), 1);
          r_phi7 = 0;
          r_phi6 = 0;
        }
        if (((((int)(*((unsigned int*)(&r_i)))) < ((int)r_x)) && (!r_call4.field1)) && r_call5.field1) {
          r_break_flag0 = 1;
        }
        if (!r_break_flag0) {
          if (((((int)(*((unsigned int*)(&r_i)))) < ((int)r_x)) && (!r_call5.field1)) && (!r_call4.field1)) {
            (*((unsigned int*)(&r_i))) = r_call5.field0;
          }
        }
      }
    }
  }
  if (((!r_phi6) && ((r_call4.field1 || r_call5.field1) || (((int)(*((unsigned int*)(&r_i)))) >= ((int)r_x)))) && (!r_phi7)) {
  }
  if (((!r_phi6) && ((r_call4.field1 || r_call5.field1) || (((int)(*((unsigned int*)(&r_i)))) >= ((int)r_x)))) && r_phi7) {
  }
  if (((r_call4.field1 || r_call5.field1) || (((int)(*((unsigned int*)(&r_i)))) >= ((int)r_x))) && r_phi6) {
    r_call3 = llvm_smul_with_overflow_i32(*((unsigned int*)(&r_y)), 2);
  }
  if ((((r_call4.field1 || r_call5.field1) || (((int)(*((unsigned int*)(&r_i)))) >= ((int)r_x))) && r_phi6) && (!r_call3.field1)) {
    (*((unsigned int*)(&r_y))) = r_call3.field0;
  }
  if ((r_call3.field1 && ((r_call4.field1 || r_call5.field1) || (((int)(*((unsigned int*)(&r_i)))) >= ((int)r_x)))) && r_phi6) {
  }
}