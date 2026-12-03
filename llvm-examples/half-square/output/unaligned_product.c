void main(int l_low, int l_h, int r_low, int r_h) {
  int l_i = 0;
  int l_y = 0;
  int l_v = 0;
  while (l_h > l_i) {
    l_i = (l_i + 1);
    l_y = (l_y + l_y);
  }
  l_v = 1;
  while (l_low > l_i) {
    l_i = (l_i + 1);
    l_y = (l_y + l_y);
  }
  char r_h_var0[4];
  char r_low_var1[4];
  char r_v[4];
  char r_y[4];
  char r_i[4];
  struct literal_struct_0 r_call5;
  struct literal_struct_0 r_call6;
  struct literal_struct_0 r_call7;
  struct literal_struct_0 r_call8;
  char r_phi9;
  char r_phi10;
  char r_phi11;
  char r_phi12;
  (*((unsigned int*)(&r_low_var1))) = r_low;
  (*((unsigned int*)(&r_h_var0))) = r_h;
  (*((unsigned int*)(&r_i))) = 0;
  (*((unsigned int*)(&r_y))) = 0;
  (*((unsigned int*)(&r_v))) = 0;
  int r_break_flag0 = 0;
  while (1 && (!r_break_flag0)) {
    r_phi10 = 0;
    r_phi9 = 1;
    if (((int)r_h) <= ((int)(*((unsigned int*)(&r_i))))) {
      r_break_flag0 = 1;
    } else {
      r_call5 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_i)), 1);
      r_phi10 = 1;
      r_phi9 = 0;
    }
    if (!r_break_flag0) {
      if ((((int)r_h) > ((int)(*((unsigned int*)(&r_i))))) && r_call5.field1) {
        r_break_flag0 = 1;
      }
      if (!r_break_flag0) {
        if ((((int)r_h) > ((int)(*((unsigned int*)(&r_i))))) && (!r_call5.field1)) {
          (*((unsigned int*)(&r_i))) = r_call5.field0;
          r_call8 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_y)), *((unsigned int*)(&r_y)));
          r_phi10 = 0;
          r_phi9 = 0;
        }
        if (((((int)r_h) > ((int)(*((unsigned int*)(&r_i))))) && (!r_call5.field1)) && r_call8.field1) {
          r_break_flag0 = 1;
        }
        if (!r_break_flag0) {
          if (((((int)r_h) > ((int)(*((unsigned int*)(&r_i))))) && (!r_call8.field1)) && (!r_call5.field1)) {
            (*((unsigned int*)(&r_y))) = r_call8.field0;
          }
        }
      }
    }
  }
  if (((!r_phi9) && ((r_call5.field1 || r_call8.field1) || (((int)r_h) <= ((int)(*((unsigned int*)(&r_i))))))) && (!r_phi10)) {
  }
  if (((!r_phi9) && ((r_call5.field1 || r_call8.field1) || (((int)r_h) <= ((int)(*((unsigned int*)(&r_i))))))) && r_phi10) {
  }
  if (((r_call5.field1 || r_call8.field1) || (((int)r_h) <= ((int)(*((unsigned int*)(&r_i)))))) && r_phi9) {
    (*((unsigned int*)(&r_v))) = 1;
    int r_break_flag1 = 0;
    while (1 && (!r_break_flag1)) {
      r_phi12 = 0;
      r_phi11 = 1;
      if (((int)r_low) <= ((int)(*((unsigned int*)(&r_i))))) {
        r_break_flag1 = 1;
      } else {
        r_call6 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_i)), 1);
        r_phi12 = 1;
        r_phi11 = 0;
      }
      if (!r_break_flag1) {
        if ((((int)r_low) > ((int)(*((unsigned int*)(&r_i))))) && r_call6.field1) {
          r_break_flag1 = 1;
        }
        if (!r_break_flag1) {
          if ((((int)r_low) > ((int)(*((unsigned int*)(&r_i))))) && (!r_call6.field1)) {
            (*((unsigned int*)(&r_i))) = r_call6.field0;
            r_call7 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_y)), *((unsigned int*)(&r_y)));
            r_phi12 = 0;
            r_phi11 = 0;
          }
          if (((((int)r_low) > ((int)(*((unsigned int*)(&r_i))))) && r_call7.field1) && (!r_call6.field1)) {
            r_break_flag1 = 1;
          }
          if (!r_break_flag1) {
            if (((((int)r_low) > ((int)(*((unsigned int*)(&r_i))))) && (!r_call7.field1)) && (!r_call6.field1)) {
              (*((unsigned int*)(&r_y))) = r_call7.field0;
            }
          }
        }
      }
    }
  }
  if ((((((r_call5.field1 || r_call8.field1) || (((int)r_h) <= ((int)(*((unsigned int*)(&r_i)))))) && ((r_call7.field1 || r_call6.field1) || (((int)r_low) <= ((int)(*((unsigned int*)(&r_i))))))) && r_phi9) && (!r_phi11)) && (!r_phi12)) {
  }
  if ((((r_phi12 && ((r_call5.field1 || r_call8.field1) || (((int)r_h) <= ((int)(*((unsigned int*)(&r_i))))))) && ((r_call7.field1 || r_call6.field1) || (((int)r_low) <= ((int)(*((unsigned int*)(&r_i))))))) && r_phi9) && (!r_phi11)) {
  }
  if (((((r_call5.field1 || r_call8.field1) || (((int)r_h) <= ((int)(*((unsigned int*)(&r_i)))))) && ((r_call7.field1 || r_call6.field1) || (((int)r_low) <= ((int)(*((unsigned int*)(&r_i))))))) && r_phi9) && r_phi11) {
  }
}