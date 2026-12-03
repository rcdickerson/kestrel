void main(int l_a[20 + 1], int l_b[20 + 1], void* r_a, void* r_b) {
  int l_i = 1;
  int l_d[20 + 1];
  while (l_i <= 20) {
    l_b[l_i] = l_a[l_i];
    l_d[l_i] = l_b[l_i - 1];
    l_i = (l_i + 1);
  }
  char r_n[8];
  char r_b_var1[8];
  char r_a_var2[8];
  char r_d[84];
  char r_j[8];
  long r_val5;
  long r_val6;
  long r_val7;
  long r_val8;
  long r_val9;
  long r_val10;
  long r_val11;
  long r_phi12;
  long r_phi13;
  long r_phi14;
  long r_phi15;
  char r_phi16;
  char r_phi17;
  char r_phi18;
  char r_phi19;
  char r_phi20;
  char r_phi21;
  (*((void**)(&r_a_var2))) = r_a;
  (*((void**)(&r_b_var1))) = r_b;
  (*((unsigned long*)(&r_n))) = 20;
  (*((unsigned long*)(&r_j))) = 1;
  llvm_memset_p0_i64(&r_d, 0, 84, 0);
  ((unsigned int*)(&r_d))[1] = (*((unsigned int*)r_b));
  int r_break_flag0 = 0;
  while (1 && (!r_break_flag0)) {
    r_phi21 = 0;
    r_phi20 = 0;
    r_phi19 = 0;
    r_phi18 = 0;
    r_phi17 = 0;
    r_phi16 = 1;
    r_phi15 = 0;
    r_phi14 = 0;
    r_phi13 = 0;
    r_phi12 = 0;
    if ((*((unsigned long*)(&r_j))) > 19) {
      r_break_flag0 = 1;
    } else {
      r_val5 = (*((unsigned long*)(&r_j)));
      r_phi21 = 0;
      r_phi20 = 0;
      r_phi19 = 0;
      r_phi18 = 0;
      r_phi17 = 1;
      r_phi16 = 0;
      r_phi15 = r_val5;
      r_phi14 = 0;
      r_phi13 = 0;
      r_phi12 = 0;
    }
    if (!r_break_flag0) {
      if (((*((unsigned long*)(&r_j))) <= 19) && (r_val5 >= 21)) {
        r_break_flag0 = 1;
      }
      if (!r_break_flag0) {
        if (((*((unsigned long*)(&r_j))) <= 19) && (r_val5 < 21)) {
          r_val6 = (*((unsigned long*)(&r_j)));
          r_phi21 = 0;
          r_phi20 = 0;
          r_phi19 = 0;
          r_phi18 = 1;
          r_phi17 = 0;
          r_phi16 = 0;
          r_phi15 = r_val5;
          r_phi14 = r_val6;
          r_phi13 = 0;
          r_phi12 = 0;
        }
        if ((((*((unsigned long*)(&r_j))) <= 19) && (r_val5 < 21)) && (r_val6 >= 21)) {
          r_break_flag0 = 1;
        }
        if (!r_break_flag0) {
          if ((((*((unsigned long*)(&r_j))) <= 19) && (r_val5 < 21)) && (r_val6 < 21)) {
            ((unsigned int*)r_b)[r_val6] = ((unsigned int*)r_a)[r_val5];
            r_val7 = (*((unsigned long*)(&r_j)));
            r_phi21 = 0;
            r_phi20 = 0;
            r_phi19 = 1;
            r_phi18 = 0;
            r_phi17 = 0;
            r_phi16 = 0;
            r_phi15 = r_val5;
            r_phi14 = r_val6;
            r_phi13 = r_val7;
            r_phi12 = 0;
          }
          if (((((*((unsigned long*)(&r_j))) <= 19) && (r_val5 < 21)) && (r_val6 < 21)) && (r_val7 >= 21)) {
            r_break_flag0 = 1;
          }
          if (!r_break_flag0) {
            if (((((*((unsigned long*)(&r_j))) <= 19) && (r_val5 < 21)) && (r_val7 < 21)) && (r_val6 < 21)) {
              r_val8 = (*((unsigned long*)(&r_j)));
              r_val9 = (r_val8 + 1);
              r_phi21 = 0;
              r_phi20 = 1;
              r_phi19 = 0;
              r_phi18 = 0;
              r_phi17 = 0;
              r_phi16 = 0;
              r_phi15 = r_val5;
              r_phi14 = r_val6;
              r_phi13 = r_val7;
              r_phi12 = r_val9;
            }
            if ((((((*((unsigned long*)(&r_j))) <= 19) && (r_val5 < 21)) && (r_val7 < 21)) && (r_val9 < r_val8)) && (r_val6 < 21)) {
              r_break_flag0 = 1;
            }
            if (!r_break_flag0) {
              if ((((((*((unsigned long*)(&r_j))) <= 19) && (r_val5 < 21)) && (r_val7 < 21)) && (r_val9 >= r_val8)) && (r_val6 < 21)) {
                r_phi21 = 1;
                r_phi20 = 0;
                r_phi19 = 0;
                r_phi18 = 0;
                r_phi17 = 0;
                r_phi16 = 0;
                r_phi15 = r_val5;
                r_phi14 = r_val6;
                r_phi13 = r_val7;
                r_phi12 = r_val9;
              }
              if (((((((*((unsigned long*)(&r_j))) <= 19) && (r_val5 < 21)) && (r_val7 < 21)) && (r_val9 >= r_val8)) && (r_val6 < 21)) && (r_val9 >= 21)) {
                r_break_flag0 = 1;
              }
              if (!r_break_flag0) {
                if (((((((*((unsigned long*)(&r_j))) <= 19) && (r_val5 < 21)) && (r_val7 < 21)) && (r_val9 >= r_val8)) && (r_val6 < 21)) && (r_val9 < 21)) {
                  ((unsigned int*)(&r_d))[r_val9] = ((unsigned int*)r_b)[r_val7];
                  r_val10 = (*((unsigned long*)(&r_j)));
                  r_val11 = (r_val10 + 1);
                  r_phi21 = 0;
                  r_phi20 = 0;
                  r_phi19 = 0;
                  r_phi18 = 0;
                  r_phi17 = 0;
                  r_phi16 = 0;
                  r_phi15 = r_val5;
                  r_phi14 = r_val6;
                  r_phi13 = r_val7;
                  r_phi12 = r_val9;
                }
                if ((((((((*((unsigned long*)(&r_j))) <= 19) && (r_val5 < 21)) && (r_val7 < 21)) && (r_val9 >= r_val8)) && (r_val6 < 21)) && (r_val9 < 21)) && (r_val11 < r_val10)) {
                  r_break_flag0 = 1;
                }
                if (!r_break_flag0) {
                  if ((((((((*((unsigned long*)(&r_j))) <= 19) && (r_val5 < 21)) && (r_val7 < 21)) && (r_val11 >= r_val10)) && (r_val9 >= r_val8)) && (r_val6 < 21)) && (r_val9 < 21)) {
                    (*((unsigned long*)(&r_j))) = r_val11;
                  }
                }
              }
            }
          }
        }
      }
    }
  }
  if ((((((((((((((*((unsigned long*)(&r_j))) > 19) || (r_val9 < r_val8)) || (r_val11 < r_val10)) || (r_val6 >= 21)) || (r_val7 >= 21)) || (r_val5 >= 21)) || (r_val9 >= 21)) && (!r_phi16)) && (!r_phi17)) && (!r_phi19)) && (!r_phi20)) && (!r_phi21)) && (!r_phi18)) {
  }
  if ((((((((((((((*((unsigned long*)(&r_j))) > 19) || (r_val9 < r_val8)) || (r_val11 < r_val10)) || (r_val6 >= 21)) || (r_val7 >= 21)) || (r_val5 >= 21)) || (r_val9 >= 21)) && (!r_phi16)) && (!r_phi17)) && (!r_phi19)) && (!r_phi20)) && (!r_phi18)) && r_phi21) {
  }
  if (((((((((((((*((unsigned long*)(&r_j))) > 19) || (r_val9 < r_val8)) || (r_val11 < r_val10)) || (r_val6 >= 21)) || (r_val7 >= 21)) || (r_val5 >= 21)) || (r_val9 >= 21)) && (!r_phi16)) && (!r_phi17)) && (!r_phi19)) && r_phi20) && (!r_phi18)) {
  }
  if ((((((((((((*((unsigned long*)(&r_j))) > 19) || (r_val9 < r_val8)) || (r_val11 < r_val10)) || (r_val6 >= 21)) || (r_val7 >= 21)) || (r_val5 >= 21)) || (r_val9 >= 21)) && (!r_phi16)) && (!r_phi17)) && r_phi19) && (!r_phi18)) {
  }
  if (((((((((((*((unsigned long*)(&r_j))) > 19) || (r_val9 < r_val8)) || (r_val6 >= 21)) || (r_val5 >= 21)) || (!((((((((*((unsigned long*)(&r_j))) > 19) || (r_val11 >= r_val10)) || (r_val9 < r_val8)) || (r_val6 >= 21)) || (r_val7 >= 21)) || (r_val5 >= 21)) || (r_val9 >= 21)))) || (!((((*((unsigned long*)(&r_j))) > 19) || (r_val7 < 21)) || (r_val6 >= 21)))) || (!(((((((*((unsigned long*)(&r_j))) > 19) || (r_val9 < r_val8)) || (r_val9 < 21)) || (r_val6 >= 21)) || (r_val7 >= 21)) || (r_val5 >= 21)))) && (!r_phi16)) && (!r_phi17)) && r_phi18) {
  }
  if (((!r_phi16) && r_phi17) && ((((((((*((unsigned long*)(&r_j))) > 19) || (r_val6 >= 21)) || (r_val7 >= 21)) || (r_val5 >= 21)) || (!((((((((*((unsigned long*)(&r_j))) > 19) || (r_val11 >= r_val10)) || (r_val9 < r_val8)) || (r_val6 >= 21)) || (r_val7 >= 21)) || (r_val5 >= 21)) || (r_val9 >= 21)))) || (!((((((*((unsigned long*)(&r_j))) > 19) || (r_val9 < r_val8)) || (r_val9 < 21)) || (r_val6 >= 21)) || (r_val7 >= 21)))) || (!(((((*((unsigned long*)(&r_j))) > 19) || (r_val9 >= r_val8)) || (r_val6 >= 21)) || (r_val7 >= 21))))) {
  }
  if (((((((((*((unsigned long*)(&r_j))) > 19) || (r_val6 >= 21)) || (r_val5 >= 21)) || (!((((((((*((unsigned long*)(&r_j))) > 19) || (r_val11 >= r_val10)) || (r_val9 < r_val8)) || (r_val6 >= 21)) || (r_val7 >= 21)) || (r_val5 >= 21)) || (r_val9 >= 21)))) || (!((((*((unsigned long*)(&r_j))) > 19) || (r_val7 < 21)) || (r_val6 >= 21)))) || (!(((((((*((unsigned long*)(&r_j))) > 19) || (r_val9 < r_val8)) || (r_val9 < 21)) || (r_val6 >= 21)) || (r_val7 >= 21)) || (r_val5 >= 21)))) || (!(((((*((unsigned long*)(&r_j))) > 19) || (r_val9 >= r_val8)) || (r_val6 >= 21)) || (r_val7 >= 21)))) && r_phi16) {
    ((unsigned int*)r_b)[20] = ((unsigned int*)r_a)[20];
  }
}