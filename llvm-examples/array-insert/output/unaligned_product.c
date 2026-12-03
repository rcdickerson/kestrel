void main(int l_A[A_SIZE], int l_val, void* r_a, int r_val) {
  int l_i = 0;
  while ((l_i < A_SIZE) && (l_A[l_i] < l_val)) {
    l_i = (l_i + 1);
  }
  int l_len = (A_SIZE + 1);
  l_A[l_i] = l_val;
  while (l_i < l_len) {
    l_i = (l_i + 1);
  }
  char r_len[8];
  char r_a_size[8];
  char r_val_var2[4];
  char r_a_var3[8];
  char r_j[8];
  long r_val5;
  long r_val6;
  long r_val7;
  long r_val8;
  long r_val9;
  long r_val10;
  long r_phi11;
  char r_phi12;
  char r_phi13;
  char r_phi14;
  (*((void**)(&r_a_var3))) = r_a;
  (*((unsigned int*)(&r_val_var2))) = r_val;
  (*((unsigned long*)(&r_a_size))) = 10;
  (*((unsigned long*)(&r_j))) = 0;
  int r_break_flag0 = 0;
  while (1 && (!r_break_flag0)) {
    r_phi13 = 0;
    r_phi12 = 1;
    r_phi11 = 0;
    if ((*((unsigned long*)(&r_j))) >= 10) {
      r_break_flag0 = 1;
    } else {
      r_val6 = (*((unsigned long*)(&r_j)));
      r_phi13 = 1;
      r_phi12 = 0;
      r_phi11 = r_val6;
    }
    if (!r_break_flag0) {
      if (((*((unsigned long*)(&r_j))) < 10) && (r_val6 >= 11)) {
        r_break_flag0 = 1;
      }
      if (!r_break_flag0) {
        if (((*((unsigned long*)(&r_j))) < 10) && (r_val6 < 11)) {
          r_phi13 = 0;
          r_phi12 = 1;
          r_phi11 = r_val6;
        }
        if ((((*((unsigned long*)(&r_j))) < 10) && (r_val6 < 11)) && (((int)((unsigned int*)r_a)[r_val6]) >= ((int)r_val))) {
          r_break_flag0 = 1;
        }
        if (!r_break_flag0) {
          if ((((*((unsigned long*)(&r_j))) < 10) && (r_val6 < 11)) && (((int)((unsigned int*)r_a)[r_val6]) < ((int)r_val))) {
            r_val7 = (*((unsigned long*)(&r_j)));
            r_val8 = (r_val7 + 1);
            r_phi13 = 0;
            r_phi12 = 0;
            r_phi11 = r_val6;
          }
          if (((((*((unsigned long*)(&r_j))) < 10) && (r_val6 < 11)) && (r_val8 < r_val7)) && (((int)((unsigned int*)r_a)[r_val6]) < ((int)r_val))) {
            r_break_flag0 = 1;
          }
          if (!r_break_flag0) {
            if (((((*((unsigned long*)(&r_j))) < 10) && (r_val6 < 11)) && (r_val8 >= r_val7)) && (((int)((unsigned int*)r_a)[r_val6]) < ((int)r_val))) {
              (*((unsigned long*)(&r_j))) = r_val8;
            }
          }
        }
      }
    }
  }
  if (((!r_phi13) && (!r_phi12)) && ((((r_val8 < r_val7) || (r_val6 >= 11)) || (((int)((unsigned int*)r_a)[r_val6]) >= ((int)r_val))) || ((*((unsigned long*)(&r_j))) >= 10))) {
  }
  if ((r_phi13 && (!r_phi12)) && ((((r_val8 < r_val7) || (r_val6 >= 11)) || (((int)((unsigned int*)r_a)[r_val6]) >= ((int)r_val))) || ((*((unsigned long*)(&r_j))) >= 10))) {
  }
  if (r_phi12 && ((((r_val8 < r_val7) || (r_val6 >= 11)) || (((int)((unsigned int*)r_a)[r_val6]) >= ((int)r_val))) || ((*((unsigned long*)(&r_j))) >= 10))) {
    (*((unsigned long*)(&r_len))) = 11;
    r_val5 = (*((unsigned long*)(&r_j)));
  }
  if ((r_phi12 && ((((r_val8 < r_val7) || (r_val6 >= 11)) || (((int)((unsigned int*)r_a)[r_val6]) >= ((int)r_val))) || ((*((unsigned long*)(&r_j))) >= 10))) && (r_val5 >= 11)) {
  }
  if ((r_phi12 && (r_val5 < 11)) && ((((r_val8 < r_val7) || (r_val6 >= 11)) || (((int)((unsigned int*)r_a)[r_val6]) >= ((int)r_val))) || ((*((unsigned long*)(&r_j))) >= 10))) {
    ((unsigned int*)r_a)[r_val5] = r_val;
    int r_break_flag1 = 0;
    while (1 && (!r_break_flag1)) {
      r_phi14 = 1;
      if ((*((unsigned long*)(&r_j))) >= 11) {
        r_break_flag1 = 1;
      } else {
        r_val9 = (*((unsigned long*)(&r_j)));
        r_val10 = (r_val9 + 1);
        r_phi14 = 0;
      }
      if (!r_break_flag1) {
        if ((r_val10 < r_val9) && ((*((unsigned long*)(&r_j))) < 11)) {
          r_break_flag1 = 1;
        }
        if (!r_break_flag1) {
          if ((r_val10 >= r_val9) && ((*((unsigned long*)(&r_j))) < 11)) {
            (*((unsigned long*)(&r_j))) = r_val10;
          }
        }
      }
    }
  }
  if ((((r_phi12 && (((*((unsigned long*)(&r_j))) >= 11) || (r_val10 < r_val9))) && (r_val5 < 11)) && ((((r_val8 < r_val7) || (r_val6 >= 11)) || (((int)((unsigned int*)r_a)[r_val6]) >= ((int)r_val))) || ((*((unsigned long*)(&r_j))) >= 10))) && (!r_phi14)) {
  }
  if ((((r_phi12 && (((*((unsigned long*)(&r_j))) >= 11) || (r_val10 < r_val9))) && (r_val5 < 11)) && ((((r_val8 < r_val7) || (r_val6 >= 11)) || (((int)((unsigned int*)r_a)[r_val6]) >= ((int)r_val))) || ((*((unsigned long*)(&r_j))) >= 10))) && r_phi14) {
  }
}