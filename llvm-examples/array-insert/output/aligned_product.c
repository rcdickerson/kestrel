/*@ assigns \nothing; */
int arb_int();
/*@ assigns \nothing;
    ensures cond != 0; */
void assume(int cond);
/*@ requires cond != 0;
    assigns \nothing; */
void sassert(int cond);
const int A_SIZE = 10;
extern int shiftArray(int* A, int idx, int amt);
void right(void* a, int val);
void _RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(long arg0, long arg1, void* arg2);
void _RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_add_overflow(void* arg0);
char alloc_d6ea669b398674e760a68487fbb40ba5[36] = "llvm-examples/array-insert/right.rs\000";
struct literal_struct_0 { void* field0; char field1[16]; } ;
struct literal_struct_0 alloc_1b6aad345a552ecadc4ef2f80a0f897d = {"llvm-examples/array-insert/right.rs", "#\000\000\000\000\000\000\000\006\000\000\000\031\000\000\000"};
struct literal_struct_0 alloc_a74a36876f5d89ac1dedf5b0e55c3dda = {"llvm-examples/array-insert/right.rs", "#\000\000\000\000\000\000\000\v\000\000\000\005\000\000\000"};
struct literal_struct_0 alloc_6a05b4f1dc13a4b1e8be83728286bf0f = {"llvm-examples/array-insert/right.rs", "#\000\000\000\000\000\000\000\016\000\000\000\r\000\000\000"};
struct literal_struct_0 alloc_c6a7a81a76189b99aa0755c4e24a8496 = {"llvm-examples/array-insert/right.rs", "#\000\000\000\000\000\000\000\a\000\000\000\r\000\000\000"};

void main() {
  int l_A[A_SIZE];
  int l_val = arb_int();
  void* r_a;
  int r_val = arb_int();
  assume(l_val == r_val);
  int l_i = 0;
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
    sassert(0);
  }
  if ((r_phi13 && (!r_phi12)) && ((((r_val8 < r_val7) || (r_val6 >= 11)) || (((int)((unsigned int*)r_a)[r_val6]) >= ((int)r_val))) || ((*((unsigned long*)(&r_j))) >= 10))) {
    sassert(0);
  }
  if (r_phi12 && ((((r_val8 < r_val7) || (r_val6 >= 11)) || (((int)((unsigned int*)r_a)[r_val6]) >= ((int)r_val))) || ((*((unsigned long*)(&r_j))) >= 10))) {
    (*((unsigned long*)(&r_len))) = 11;
    r_val5 = (*((unsigned long*)(&r_j)));
  }
  while ((l_i < A_SIZE) && (l_A[l_i] < l_val)) {
    l_i = (l_i + 1);
  }
  int l_len = (A_SIZE + 1);
  l_A[l_i] = l_val;
  while (l_i < l_len) {
    l_i = (l_i + 1);
  }
  if ((r_phi12 && ((((r_val8 < r_val7) || (r_val6 >= 11)) || (((int)((unsigned int*)r_a)[r_val6]) >= ((int)r_val))) || ((*((unsigned long*)(&r_j))) >= 10))) && (r_val5 >= 11)) {
    sassert(0);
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
    sassert(0);
  }
  if ((((r_phi12 && (((*((unsigned long*)(&r_j))) >= 11) || (r_val10 < r_val9))) && (r_val5 < 11)) && ((((r_val8 < r_val7) || (r_val6 >= 11)) || (((int)((unsigned int*)r_a)[r_val6]) >= ((int)r_val))) || ((*((unsigned long*)(&r_j))) >= 10))) && r_phi14) {
  }
  sassert(l_i == (*((unsigned long*)(&r_j))));
}