void main(int l_a[10 + 1], void* r_a) {
  int l_max = l_a[0];
  int l_maxi = 0;
  int l_i = 0;
  while (l_i < 10) {
    if (l_max < l_a[l_i]) {
      l_max = l_a[l_i];
      l_maxi = l_i;
    }
    l_i = (l_i + 1);
  }
  int l_t = l_a[10];
  l_a[10] = l_max;
  l_a[l_maxi] = l_t;
  char r_t[4];
  char r_n[8];
  char r_a_var2[8];
  char r_maxi[8];
  char r_max[4];
  char r_j[8];
  long r_val6;
  long r_val7;
  long r_val8;
  long r_val9;
  int r_val10;
  long r_val11;
  long r_phi12;
  long r_phi13;
  long r_phi14;
  char r_phi15;
  char r_phi16;
  char r_phi17;
  char r_phi18;
  (*((void**)(&r_a_var2))) = r_a;
  (*((unsigned long*)(&r_n))) = 10;
  (*((unsigned long*)(&r_j))) = 0;
  (*((unsigned int*)(&r_max))) = 0;
  (*((unsigned long*)(&r_maxi))) = 0;
  int r_break_flag0 = 0;
  while (1 && (!r_break_flag0)) {
    r_phi18 = 0;
    r_phi17 = 0;
    r_phi16 = 0;
    r_phi15 = 1;
    r_phi14 = 0;
    r_phi13 = 0;
    r_phi12 = 0;
    if ((*((unsigned long*)(&r_j))) >= 10) {
      r_break_flag0 = 1;
    } else {
      if ((*((unsigned long*)(&r_j))) == 0) {
        (*((unsigned int*)(&r_max))) = (*((unsigned int*)r_a));
        (*((unsigned long*)(&r_maxi))) = 0;
      }
      r_val6 = (*((unsigned long*)(&r_j)));
      r_phi18 = 0;
      r_phi17 = 0;
      r_phi16 = 1;
      r_phi15 = 0;
      r_phi14 = r_val6;
      r_phi13 = 0;
      r_phi12 = 0;
    }
    if (!r_break_flag0) {
      if (((*((unsigned long*)(&r_j))) < 10) && (r_val6 >= 11)) {
        r_break_flag0 = 1;
      }
      if (!r_break_flag0) {
        if ((((*((unsigned long*)(&r_j))) < 10) && (((int)(*((unsigned int*)(&r_max)))) < ((int)((unsigned int*)r_a)[r_val6]))) && (r_val6 < 11)) {
          r_val7 = (*((unsigned long*)(&r_j)));
          r_phi18 = 0;
          r_phi17 = 1;
          r_phi16 = 0;
          r_phi15 = 0;
          r_phi14 = r_val6;
          r_phi13 = r_val7;
          r_phi12 = 0;
        }
        if (((((*((unsigned long*)(&r_j))) < 10) && (((int)(*((unsigned int*)(&r_max)))) < ((int)((unsigned int*)r_a)[r_val6]))) && (r_val6 < 11)) && (r_val7 >= 11)) {
          r_break_flag0 = 1;
        }
        if (!r_break_flag0) {
          if (((((*((unsigned long*)(&r_j))) < 10) && (((int)(*((unsigned int*)(&r_max)))) < ((int)((unsigned int*)r_a)[r_val6]))) && (r_val6 < 11)) && (r_val7 < 11)) {
            (*((unsigned int*)(&r_max))) = ((unsigned int*)r_a)[r_val7];
            (*((unsigned long*)(&r_maxi))) = (*((unsigned long*)(&r_j)));
          }
          if (((((*((unsigned long*)(&r_j))) < 10) && ((r_val7 < 11) || (((int)(*((unsigned int*)(&r_max)))) >= ((int)((unsigned int*)r_a)[r_val6])))) && (r_val6 < 11)) && ((*((unsigned long*)(&r_j))) == 10)) {
            r_val10 = ((unsigned int*)r_a)[10];
            (*((unsigned int*)(&r_t))) = r_val10;
            ((unsigned int*)r_a)[10] = (*((unsigned int*)(&r_max)));
            r_val11 = (*((unsigned long*)(&r_maxi)));
            r_phi18 = 1;
            r_phi17 = 0;
            r_phi16 = 0;
            r_phi15 = 0;
            r_phi14 = r_val6;
            r_phi13 = 0;
            r_phi12 = r_val11;
          }
          if ((((((*((unsigned long*)(&r_j))) < 10) && ((r_val7 < 11) || (((int)(*((unsigned int*)(&r_max)))) >= ((int)((unsigned int*)r_a)[r_val6])))) && (r_val11 >= 11)) && (r_val6 < 11)) && ((*((unsigned long*)(&r_j))) == 10)) {
            r_break_flag0 = 1;
          }
          if (!r_break_flag0) {
            if ((((((*((unsigned long*)(&r_j))) < 10) && ((r_val7 < 11) || (((int)(*((unsigned int*)(&r_max)))) >= ((int)((unsigned int*)r_a)[r_val6])))) && (r_val6 < 11)) && (r_val11 < 11)) && ((*((unsigned long*)(&r_j))) == 10)) {
              ((unsigned int*)r_a)[r_val11] = r_val10;
            }
            if (((((*((unsigned long*)(&r_j))) < 10) && ((r_val7 < 11) || (((int)(*((unsigned int*)(&r_max)))) >= ((int)((unsigned int*)r_a)[r_val6])))) && (r_val6 < 11)) && ((r_val11 < 11) || ((*((unsigned long*)(&r_j))) != 10))) {
              r_val8 = (*((unsigned long*)(&r_j)));
              r_val9 = (r_val8 + 1);
              r_phi18 = 0;
              r_phi17 = 0;
              r_phi16 = 0;
              r_phi15 = 0;
              r_phi14 = r_val6;
              r_phi13 = 0;
              r_phi12 = 0;
            }
            if ((((((*((unsigned long*)(&r_j))) < 10) && ((r_val7 < 11) || (((int)(*((unsigned int*)(&r_max)))) >= ((int)((unsigned int*)r_a)[r_val6])))) && (r_val6 < 11)) && ((r_val11 < 11) || ((*((unsigned long*)(&r_j))) != 10))) && (r_val9 < r_val8)) {
              r_break_flag0 = 1;
            }
            if (!r_break_flag0) {
              if ((((((*((unsigned long*)(&r_j))) < 10) && ((r_val7 < 11) || (((int)(*((unsigned int*)(&r_max)))) >= ((int)((unsigned int*)r_a)[r_val6])))) && (r_val6 < 11)) && ((r_val11 < 11) || ((*((unsigned long*)(&r_j))) != 10))) && (r_val9 >= r_val8)) {
                (*((unsigned long*)(&r_j))) = r_val9;
              }
            }
          }
        }
      }
    }
  }
  if (((((!r_phi15) && (!r_phi17)) && (!r_phi16)) && (((((r_val6 >= 11) || (!((r_val7 < 11) || (((int)(*((unsigned int*)(&r_max)))) >= ((int)((unsigned int*)r_a)[r_val6]))))) || ((*((unsigned long*)(&r_j))) >= 10)) || (!((((r_val6 >= 11) || (r_val11 < 11)) || ((*((unsigned long*)(&r_j))) != 10)) || ((*((unsigned long*)(&r_j))) >= 10)))) || (!(((r_val6 >= 11) || (r_val9 >= r_val8)) || ((*((unsigned long*)(&r_j))) >= 10))))) && (!r_phi18)) {
  }
  if ((((r_phi18 && (!r_phi15)) && (!r_phi17)) && (!r_phi16)) && (((((r_val6 >= 11) || (!((r_val7 < 11) || (((int)(*((unsigned int*)(&r_max)))) >= ((int)((unsigned int*)r_a)[r_val6]))))) || ((*((unsigned long*)(&r_j))) >= 10)) || (!((((r_val6 >= 11) || (r_val11 < 11)) || ((*((unsigned long*)(&r_j))) != 10)) || ((*((unsigned long*)(&r_j))) >= 10)))) || (!(((r_val6 >= 11) || (r_val9 >= r_val8)) || ((*((unsigned long*)(&r_j))) >= 10))))) {
  }
  if ((((!r_phi15) && r_phi17) && (!r_phi16)) && (((((r_val6 >= 11) || (!((r_val7 < 11) || (((int)(*((unsigned int*)(&r_max)))) >= ((int)((unsigned int*)r_a)[r_val6]))))) || ((*((unsigned long*)(&r_j))) >= 10)) || (!((((r_val6 >= 11) || (r_val11 < 11)) || ((*((unsigned long*)(&r_j))) != 10)) || ((*((unsigned long*)(&r_j))) >= 10)))) || (!(((r_val6 >= 11) || (r_val9 >= r_val8)) || ((*((unsigned long*)(&r_j))) >= 10))))) {
  }
  if (((!r_phi15) && (((((r_val6 >= 11) || (!((r_val7 < 11) || (((int)(*((unsigned int*)(&r_max)))) >= ((int)((unsigned int*)r_a)[r_val6]))))) || ((*((unsigned long*)(&r_j))) >= 10)) || (!((((r_val6 >= 11) || (r_val11 < 11)) || ((*((unsigned long*)(&r_j))) != 10)) || ((*((unsigned long*)(&r_j))) >= 10)))) || (!(((r_val6 >= 11) || (r_val9 >= r_val8)) || ((*((unsigned long*)(&r_j))) >= 10))))) && r_phi16) {
  }
  if (r_phi15 && (((((r_val6 >= 11) || ((*((unsigned long*)(&r_j))) >= 10)) || (!((((r_val6 >= 11) || (r_val11 < 11)) || ((*((unsigned long*)(&r_j))) != 10)) || ((*((unsigned long*)(&r_j))) >= 10)))) || (!(((r_val6 >= 11) || (r_val9 >= r_val8)) || ((*((unsigned long*)(&r_j))) >= 10)))) || (!((((r_val6 >= 11) || (r_val7 < 11)) || (((int)(*((unsigned int*)(&r_max)))) >= ((int)((unsigned int*)r_a)[r_val6]))) || ((*((unsigned long*)(&r_j))) >= 10))))) {
  }
}