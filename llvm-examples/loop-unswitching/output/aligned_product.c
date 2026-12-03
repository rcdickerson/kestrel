/*@ assigns \nothing; */
int arb_int();
/*@ assigns \nothing;
    ensures cond != 0; */
void assume(int cond);
/*@ requires cond != 0;
    assigns \nothing; */
void sassert(int cond);
void right(void* a, void* b, void* c, int k, int x);
struct literal_struct_0 { int field0; char field1; } ;
void _RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(long arg0, long arg1, void* arg2);
struct literal_struct_0 llvm_sadd_with_overflow_i32(int arg0, int arg1);
void _RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_add_overflow(void* arg0);
void _RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_sub_overflow(void* arg0);
struct literal_struct_0 llvm_smul_with_overflow_i32(int arg0, int arg1);
void _RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_mul_overflow(void* arg0);
char alloc_df9fb36b3e50035d5a26429439c29ed9[40] = "llvm-examples/loop-unswitching/right.rs\000";
struct literal_struct_1 { void* field0; char field1[16]; } ;
struct literal_struct_1 alloc_419ef0d9175c3c3d25b6349e67ee0cbd = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\016\000\000\000\024\000\000\000"};
struct literal_struct_1 alloc_d2d5579a465f4b0e260596020158df10 = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\016\000\000\000\r\000\000\000"};
struct literal_struct_1 alloc_3851e86263c4f1dc61060dfc24bfb5f8 = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\017\000\000\000\026\000\000\000"};
struct literal_struct_1 alloc_e3f13fad5a0fb42e992397669711c193 = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\017\000\000\000\024\000\000\000"};
struct literal_struct_1 alloc_a71056d669a165115308cd734a984c01 = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\017\000\000\000!\000\000\000"};
struct literal_struct_1 alloc_bb2f62fcbec2afd6481e273b7e37fcc1 = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\017\000\000\000\037\000\000\000"};
struct literal_struct_1 alloc_31ffd0f23462b2f4117f2c5301d8027b = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\017\000\000\000\r\000\000\000"};
struct literal_struct_1 alloc_abbc3ba085879e0c58420fdd90df364b = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\020\000\000\000\021\000\000\000"};
struct literal_struct_1 alloc_a431e0af1f0a773d7894a8f7648fcbbb = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\a\000\000\000\024\000\000\000"};
struct literal_struct_1 alloc_86a95f0408d87e2b4012bd6715ad108d = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\a\000\000\000\r\000\000\000"};
struct literal_struct_1 alloc_72db5233068273f5dabaebf836ed1389 = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\b\000\000\000\024\000\000\000"};
struct literal_struct_1 alloc_40b9f4e097b3d8001419ebb57560c155 = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\b\000\000\000\033\000\000\000"};
struct literal_struct_1 alloc_6ccfbbdd552b4c0101c2de9d1f6e9ee2 = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\b\000\000\000\r\000\000\000"};
struct literal_struct_1 alloc_9a0d9beb0fd0d5747443c939bdea398d = {"llvm-examples/loop-unswitching/right.rs", "'\000\000\000\000\000\000\000\t\000\000\000\021\000\000\000"};

void main() {
  int l_a[10];
  int l_b[10];
  int l_c[10];
  int l_k = arb_int();
  int l_x = arb_int();
  void* r_a;
  void* r_b;
  void* r_c;
  int r_k = arb_int();
  int r_x = arb_int();
  assume((l_k == r_k) && (l_x == r_x));
  int _i = 0;
  while (_i < 10) {
    assume((l_a[_i] == ((unsigned int*)r_a)[_i]) && ((l_b[_i] == ((unsigned int*)r_b)[_i]) && (l_c[_i] == ((unsigned int*)r_c)[_i])));
    _i = (_i + 1);
  }
  char r_n[8];
  char r_x_var1[4];
  char r_k_var2[4];
  char r_c_var3[8];
  char r_b_var4[8];
  char r_a_var5[8];
  char r_j[8];
  char r_j_var7[8];
  long r_val8;
  struct literal_struct_0 r_call9;
  long r_val10;
  long r_val11;
  long r_val12;
  long r_val13;
  long r_val14;
  struct literal_struct_0 r_call15;
  long r_val16;
  long r_val17;
  long r_val18;
  long r_val19;
  struct literal_struct_0 r_call20;
  long r_val21;
  long r_val22;
  long r_val23;
  struct literal_struct_0 r_call24;
  long r_val25;
  long r_val26;
  long r_val27;
  long r_phi28;
  long r_phi29;
  long r_phi30;
  long r_phi31;
  long r_phi32;
  char r_phi33;
  char r_phi34;
  char r_phi35;
  char r_phi36;
  char r_phi37;
  char r_phi38;
  char r_phi39;
  char r_phi40;
  char r_phi41;
  char r_phi42;
  long r_phi43;
  long r_phi44;
  long r_phi45;
  long r_phi46;
  long r_phi47;
  char r_phi48;
  char r_phi49;
  char r_phi50;
  char r_phi51;
  char r_phi52;
  char r_phi53;
  char r_phi54;
  char r_phi55;
  (*((void**)(&r_a_var5))) = r_a;
  (*((void**)(&r_b_var4))) = r_b;
  (*((void**)(&r_c_var3))) = r_c;
  (*((unsigned int*)(&r_k_var2))) = r_k;
  (*((unsigned int*)(&r_x_var1))) = r_x;
  (*((unsigned long*)(&r_n))) = 10;
  int l_i = 0;
  if (((int)r_x) >= 7) {
    (*((unsigned long*)(&r_j))) = 0;
    int r_break_flag0 = 0;
    while ((l_i < 10) && (1 && (!r_break_flag0))) {
      l_a[l_i] = (l_a[l_i] + l_k);
      if (l_x < 7) {
        l_b[l_i] = (l_a[l_i] * l_c[l_i]);
      } else {
        l_b[l_i] = (l_a[l_i - 1] * l_b[l_i - 1]);
      }
      l_i = (l_i + 1);
      r_phi42 = 0;
      r_phi41 = 0;
      r_phi40 = 0;
      r_phi39 = 0;
      r_phi38 = 0;
      r_phi37 = 0;
      r_phi36 = 0;
      r_phi35 = 0;
      r_phi34 = 0;
      r_phi33 = 1;
      r_phi32 = 0;
      r_phi31 = 0;
      r_phi30 = 0;
      r_phi29 = 0;
      r_phi28 = 0;
      if ((*((unsigned long*)(&r_j))) >= 10) {
        r_break_flag0 = 1;
      } else {
        r_val8 = (*((unsigned long*)(&r_j)));
        r_phi42 = 0;
        r_phi41 = 0;
        r_phi40 = 0;
        r_phi39 = 0;
        r_phi38 = 0;
        r_phi37 = 0;
        r_phi36 = 0;
        r_phi35 = 0;
        r_phi34 = 1;
        r_phi33 = 0;
        r_phi32 = r_val8;
        r_phi31 = 0;
        r_phi30 = 0;
        r_phi29 = 0;
        r_phi28 = 0;
      }
      if (!r_break_flag0) {
        if (((*((unsigned long*)(&r_j))) < 10) && (r_val8 >= 10)) {
          r_break_flag0 = 1;
        }
        if (!r_break_flag0) {
          if (((*((unsigned long*)(&r_j))) < 10) && (r_val8 < 10)) {
            r_call9 = llvm_sadd_with_overflow_i32(((unsigned int*)r_a)[r_val8], r_k);
            r_phi42 = 0;
            r_phi41 = 0;
            r_phi40 = 0;
            r_phi39 = 0;
            r_phi38 = 0;
            r_phi37 = 0;
            r_phi36 = 0;
            r_phi35 = 1;
            r_phi34 = 0;
            r_phi33 = 0;
            r_phi32 = r_val8;
            r_phi31 = 0;
            r_phi30 = 0;
            r_phi29 = 0;
            r_phi28 = 0;
          }
          if ((((*((unsigned long*)(&r_j))) < 10) && r_call9.field1) && (r_val8 < 10)) {
            r_break_flag0 = 1;
          }
          if (!r_break_flag0) {
            if ((((*((unsigned long*)(&r_j))) < 10) && (!r_call9.field1)) && (r_val8 < 10)) {
              r_val10 = (*((unsigned long*)(&r_j)));
              r_phi42 = 0;
              r_phi41 = 0;
              r_phi40 = 0;
              r_phi39 = 0;
              r_phi38 = 0;
              r_phi37 = 0;
              r_phi36 = 1;
              r_phi35 = 0;
              r_phi34 = 0;
              r_phi33 = 0;
              r_phi32 = r_val8;
              r_phi31 = r_val10;
              r_phi30 = 0;
              r_phi29 = 0;
              r_phi28 = 0;
            }
            if (((((*((unsigned long*)(&r_j))) < 10) && (!r_call9.field1)) && (r_val8 < 10)) && (r_val10 >= 10)) {
              r_break_flag0 = 1;
            }
            if (!r_break_flag0) {
              if (((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val8 < 10)) {
                ((unsigned int*)r_a)[r_val10] = r_call9.field0;
                r_val11 = (*((unsigned long*)(&r_j)));
                r_val12 = (r_val11 - 1);
                r_phi42 = 0;
                r_phi41 = 0;
                r_phi40 = 0;
                r_phi39 = 0;
                r_phi38 = 0;
                r_phi37 = 1;
                r_phi36 = 0;
                r_phi35 = 0;
                r_phi34 = 0;
                r_phi33 = 0;
                r_phi32 = r_val8;
                r_phi31 = r_val10;
                r_phi30 = r_val12;
                r_phi29 = 0;
                r_phi28 = 0;
              }
              if ((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val8 < 10)) && (r_val11 < 1)) {
                r_break_flag0 = 1;
              }
              if (!r_break_flag0) {
                if ((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val8 < 10)) && (r_val11 >= 1)) {
                  r_phi42 = 0;
                  r_phi41 = 0;
                  r_phi40 = 0;
                  r_phi39 = 0;
                  r_phi38 = 1;
                  r_phi37 = 0;
                  r_phi36 = 0;
                  r_phi35 = 0;
                  r_phi34 = 0;
                  r_phi33 = 0;
                  r_phi32 = r_val8;
                  r_phi31 = r_val10;
                  r_phi30 = r_val12;
                  r_phi29 = 0;
                  r_phi28 = 0;
                }
                if (((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val12 >= 10)) {
                  r_break_flag0 = 1;
                }
                if (!r_break_flag0) {
                  if (((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) {
                    r_val13 = (*((unsigned long*)(&r_j)));
                    r_val14 = (r_val13 - 1);
                    r_phi42 = 0;
                    r_phi41 = 0;
                    r_phi40 = 0;
                    r_phi39 = 1;
                    r_phi38 = 0;
                    r_phi37 = 0;
                    r_phi36 = 0;
                    r_phi35 = 0;
                    r_phi34 = 0;
                    r_phi33 = 0;
                    r_phi32 = r_val8;
                    r_phi31 = r_val10;
                    r_phi30 = r_val12;
                    r_phi29 = r_val14;
                    r_phi28 = 0;
                  }
                  if ((((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (r_val13 < 1)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) {
                    r_break_flag0 = 1;
                  }
                  if (!r_break_flag0) {
                    if ((((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) {
                      r_phi42 = 0;
                      r_phi41 = 0;
                      r_phi40 = 1;
                      r_phi39 = 0;
                      r_phi38 = 0;
                      r_phi37 = 0;
                      r_phi36 = 0;
                      r_phi35 = 0;
                      r_phi34 = 0;
                      r_phi33 = 0;
                      r_phi32 = r_val8;
                      r_phi31 = r_val10;
                      r_phi30 = r_val12;
                      r_phi29 = r_val14;
                      r_phi28 = 0;
                    }
                    if (((((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && (r_val14 >= 10)) {
                      r_break_flag0 = 1;
                    }
                    if (!r_break_flag0) {
                      if (((((((((*((unsigned long*)(&r_j))) < 10) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) {
                        r_call15 = llvm_smul_with_overflow_i32(((unsigned int*)r_a)[r_val12], ((unsigned int*)r_b)[r_val14]);
                        r_phi42 = 0;
                        r_phi41 = 1;
                        r_phi40 = 0;
                        r_phi39 = 0;
                        r_phi38 = 0;
                        r_phi37 = 0;
                        r_phi36 = 0;
                        r_phi35 = 0;
                        r_phi34 = 0;
                        r_phi33 = 0;
                        r_phi32 = r_val8;
                        r_phi31 = r_val10;
                        r_phi30 = r_val12;
                        r_phi29 = r_val14;
                        r_phi28 = 0;
                      }
                      if ((((((((((*((unsigned long*)(&r_j))) < 10) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && r_call15.field1) {
                        r_break_flag0 = 1;
                      }
                      if (!r_break_flag0) {
                        if ((((((((((*((unsigned long*)(&r_j))) < 10) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && (!r_call15.field1)) {
                          r_val16 = (*((unsigned long*)(&r_j)));
                          r_phi42 = 1;
                          r_phi41 = 0;
                          r_phi40 = 0;
                          r_phi39 = 0;
                          r_phi38 = 0;
                          r_phi37 = 0;
                          r_phi36 = 0;
                          r_phi35 = 0;
                          r_phi34 = 0;
                          r_phi33 = 0;
                          r_phi32 = r_val8;
                          r_phi31 = r_val10;
                          r_phi30 = r_val12;
                          r_phi29 = r_val14;
                          r_phi28 = r_val16;
                        }
                        if (((((((((((*((unsigned long*)(&r_j))) < 10) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && (r_val16 >= 10)) && (!r_call15.field1)) {
                          r_break_flag0 = 1;
                        }
                        if (!r_break_flag0) {
                          if (((((((((((*((unsigned long*)(&r_j))) < 10) && (r_val16 < 10)) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && (!r_call15.field1)) {
                            ((unsigned int*)r_b)[r_val16] = r_call15.field0;
                            r_val17 = (*((unsigned long*)(&r_j)));
                            r_val18 = (r_val17 + 1);
                            r_phi42 = 0;
                            r_phi41 = 0;
                            r_phi40 = 0;
                            r_phi39 = 0;
                            r_phi38 = 0;
                            r_phi37 = 0;
                            r_phi36 = 0;
                            r_phi35 = 0;
                            r_phi34 = 0;
                            r_phi33 = 0;
                            r_phi32 = r_val8;
                            r_phi31 = r_val10;
                            r_phi30 = r_val12;
                            r_phi29 = r_val14;
                            r_phi28 = r_val16;
                          }
                          if ((((((((((((*((unsigned long*)(&r_j))) < 10) && (r_val16 < 10)) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && (!r_call15.field1)) && (r_val18 < r_val17)) {
                            r_break_flag0 = 1;
                          }
                          if (!r_break_flag0) {
                            if ((((((((((((*((unsigned long*)(&r_j))) < 10) && (r_val16 < 10)) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && (!r_call15.field1)) && (r_val18 >= r_val17)) {
                              (*((unsigned long*)(&r_j))) = r_val18;
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
    if (l_i < 10) {
      while (l_i < 10) {
        assume(!(1 && (!r_break_flag0)));
        l_a[l_i] = (l_a[l_i] + l_k);
        if (l_x < 7) {
          l_b[l_i] = (l_a[l_i] * l_c[l_i]);
        } else {
          l_b[l_i] = (l_a[l_i - 1] * l_b[l_i - 1]);
        }
        l_i = (l_i + 1);
      }
    }
    if (1 && (!r_break_flag0)) {
      while (1 && (!r_break_flag0)) {
        assume(!(l_i < 10));
        r_phi42 = 0;
        r_phi41 = 0;
        r_phi40 = 0;
        r_phi39 = 0;
        r_phi38 = 0;
        r_phi37 = 0;
        r_phi36 = 0;
        r_phi35 = 0;
        r_phi34 = 0;
        r_phi33 = 1;
        r_phi32 = 0;
        r_phi31 = 0;
        r_phi30 = 0;
        r_phi29 = 0;
        r_phi28 = 0;
        if ((*((unsigned long*)(&r_j))) >= 10) {
          r_break_flag0 = 1;
        } else {
          r_val8 = (*((unsigned long*)(&r_j)));
          r_phi42 = 0;
          r_phi41 = 0;
          r_phi40 = 0;
          r_phi39 = 0;
          r_phi38 = 0;
          r_phi37 = 0;
          r_phi36 = 0;
          r_phi35 = 0;
          r_phi34 = 1;
          r_phi33 = 0;
          r_phi32 = r_val8;
          r_phi31 = 0;
          r_phi30 = 0;
          r_phi29 = 0;
          r_phi28 = 0;
        }
        if (!r_break_flag0) {
          if (((*((unsigned long*)(&r_j))) < 10) && (r_val8 >= 10)) {
            r_break_flag0 = 1;
          }
          if (!r_break_flag0) {
            if (((*((unsigned long*)(&r_j))) < 10) && (r_val8 < 10)) {
              r_call9 = llvm_sadd_with_overflow_i32(((unsigned int*)r_a)[r_val8], r_k);
              r_phi42 = 0;
              r_phi41 = 0;
              r_phi40 = 0;
              r_phi39 = 0;
              r_phi38 = 0;
              r_phi37 = 0;
              r_phi36 = 0;
              r_phi35 = 1;
              r_phi34 = 0;
              r_phi33 = 0;
              r_phi32 = r_val8;
              r_phi31 = 0;
              r_phi30 = 0;
              r_phi29 = 0;
              r_phi28 = 0;
            }
            if ((((*((unsigned long*)(&r_j))) < 10) && r_call9.field1) && (r_val8 < 10)) {
              r_break_flag0 = 1;
            }
            if (!r_break_flag0) {
              if ((((*((unsigned long*)(&r_j))) < 10) && (!r_call9.field1)) && (r_val8 < 10)) {
                r_val10 = (*((unsigned long*)(&r_j)));
                r_phi42 = 0;
                r_phi41 = 0;
                r_phi40 = 0;
                r_phi39 = 0;
                r_phi38 = 0;
                r_phi37 = 0;
                r_phi36 = 1;
                r_phi35 = 0;
                r_phi34 = 0;
                r_phi33 = 0;
                r_phi32 = r_val8;
                r_phi31 = r_val10;
                r_phi30 = 0;
                r_phi29 = 0;
                r_phi28 = 0;
              }
              if (((((*((unsigned long*)(&r_j))) < 10) && (!r_call9.field1)) && (r_val8 < 10)) && (r_val10 >= 10)) {
                r_break_flag0 = 1;
              }
              if (!r_break_flag0) {
                if (((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val8 < 10)) {
                  ((unsigned int*)r_a)[r_val10] = r_call9.field0;
                  r_val11 = (*((unsigned long*)(&r_j)));
                  r_val12 = (r_val11 - 1);
                  r_phi42 = 0;
                  r_phi41 = 0;
                  r_phi40 = 0;
                  r_phi39 = 0;
                  r_phi38 = 0;
                  r_phi37 = 1;
                  r_phi36 = 0;
                  r_phi35 = 0;
                  r_phi34 = 0;
                  r_phi33 = 0;
                  r_phi32 = r_val8;
                  r_phi31 = r_val10;
                  r_phi30 = r_val12;
                  r_phi29 = 0;
                  r_phi28 = 0;
                }
                if ((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val8 < 10)) && (r_val11 < 1)) {
                  r_break_flag0 = 1;
                }
                if (!r_break_flag0) {
                  if ((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val8 < 10)) && (r_val11 >= 1)) {
                    r_phi42 = 0;
                    r_phi41 = 0;
                    r_phi40 = 0;
                    r_phi39 = 0;
                    r_phi38 = 1;
                    r_phi37 = 0;
                    r_phi36 = 0;
                    r_phi35 = 0;
                    r_phi34 = 0;
                    r_phi33 = 0;
                    r_phi32 = r_val8;
                    r_phi31 = r_val10;
                    r_phi30 = r_val12;
                    r_phi29 = 0;
                    r_phi28 = 0;
                  }
                  if (((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val12 >= 10)) {
                    r_break_flag0 = 1;
                  }
                  if (!r_break_flag0) {
                    if (((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) {
                      r_val13 = (*((unsigned long*)(&r_j)));
                      r_val14 = (r_val13 - 1);
                      r_phi42 = 0;
                      r_phi41 = 0;
                      r_phi40 = 0;
                      r_phi39 = 1;
                      r_phi38 = 0;
                      r_phi37 = 0;
                      r_phi36 = 0;
                      r_phi35 = 0;
                      r_phi34 = 0;
                      r_phi33 = 0;
                      r_phi32 = r_val8;
                      r_phi31 = r_val10;
                      r_phi30 = r_val12;
                      r_phi29 = r_val14;
                      r_phi28 = 0;
                    }
                    if ((((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (r_val13 < 1)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) {
                      r_break_flag0 = 1;
                    }
                    if (!r_break_flag0) {
                      if ((((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) {
                        r_phi42 = 0;
                        r_phi41 = 0;
                        r_phi40 = 1;
                        r_phi39 = 0;
                        r_phi38 = 0;
                        r_phi37 = 0;
                        r_phi36 = 0;
                        r_phi35 = 0;
                        r_phi34 = 0;
                        r_phi33 = 0;
                        r_phi32 = r_val8;
                        r_phi31 = r_val10;
                        r_phi30 = r_val12;
                        r_phi29 = r_val14;
                        r_phi28 = 0;
                      }
                      if (((((((((*((unsigned long*)(&r_j))) < 10) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && (r_val14 >= 10)) {
                        r_break_flag0 = 1;
                      }
                      if (!r_break_flag0) {
                        if (((((((((*((unsigned long*)(&r_j))) < 10) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) {
                          r_call15 = llvm_smul_with_overflow_i32(((unsigned int*)r_a)[r_val12], ((unsigned int*)r_b)[r_val14]);
                          r_phi42 = 0;
                          r_phi41 = 1;
                          r_phi40 = 0;
                          r_phi39 = 0;
                          r_phi38 = 0;
                          r_phi37 = 0;
                          r_phi36 = 0;
                          r_phi35 = 0;
                          r_phi34 = 0;
                          r_phi33 = 0;
                          r_phi32 = r_val8;
                          r_phi31 = r_val10;
                          r_phi30 = r_val12;
                          r_phi29 = r_val14;
                          r_phi28 = 0;
                        }
                        if ((((((((((*((unsigned long*)(&r_j))) < 10) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && r_call15.field1) {
                          r_break_flag0 = 1;
                        }
                        if (!r_break_flag0) {
                          if ((((((((((*((unsigned long*)(&r_j))) < 10) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && (!r_call15.field1)) {
                            r_val16 = (*((unsigned long*)(&r_j)));
                            r_phi42 = 1;
                            r_phi41 = 0;
                            r_phi40 = 0;
                            r_phi39 = 0;
                            r_phi38 = 0;
                            r_phi37 = 0;
                            r_phi36 = 0;
                            r_phi35 = 0;
                            r_phi34 = 0;
                            r_phi33 = 0;
                            r_phi32 = r_val8;
                            r_phi31 = r_val10;
                            r_phi30 = r_val12;
                            r_phi29 = r_val14;
                            r_phi28 = r_val16;
                          }
                          if (((((((((((*((unsigned long*)(&r_j))) < 10) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && (r_val16 >= 10)) && (!r_call15.field1)) {
                            r_break_flag0 = 1;
                          }
                          if (!r_break_flag0) {
                            if (((((((((((*((unsigned long*)(&r_j))) < 10) && (r_val16 < 10)) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && (!r_call15.field1)) {
                              ((unsigned int*)r_b)[r_val16] = r_call15.field0;
                              r_val17 = (*((unsigned long*)(&r_j)));
                              r_val18 = (r_val17 + 1);
                              r_phi42 = 0;
                              r_phi41 = 0;
                              r_phi40 = 0;
                              r_phi39 = 0;
                              r_phi38 = 0;
                              r_phi37 = 0;
                              r_phi36 = 0;
                              r_phi35 = 0;
                              r_phi34 = 0;
                              r_phi33 = 0;
                              r_phi32 = r_val8;
                              r_phi31 = r_val10;
                              r_phi30 = r_val12;
                              r_phi29 = r_val14;
                              r_phi28 = r_val16;
                            }
                            if ((((((((((((*((unsigned long*)(&r_j))) < 10) && (r_val16 < 10)) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && (!r_call15.field1)) && (r_val18 < r_val17)) {
                              r_break_flag0 = 1;
                            }
                            if (!r_break_flag0) {
                              if ((((((((((((*((unsigned long*)(&r_j))) < 10) && (r_val16 < 10)) && (r_val14 < 10)) && (r_val10 < 10)) && (!r_call9.field1)) && (r_val12 < 10)) && (r_val8 < 10)) && (r_val11 >= 1)) && (r_val13 >= 1)) && (!r_call15.field1)) && (r_val18 >= r_val17)) {
                                (*((unsigned long*)(&r_j))) = r_val18;
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  } else {
    while (l_i < 10) {
      l_a[l_i] = (l_a[l_i] + l_k);
      if (l_x < 7) {
        l_b[l_i] = (l_a[l_i] * l_c[l_i]);
      } else {
        l_b[l_i] = (l_a[l_i - 1] * l_b[l_i - 1]);
      }
      l_i = (l_i + 1);
    }
  }
  if ((((((((((((((int)r_x) >= 7) && (!r_phi33)) && (!r_phi42)) && (!r_phi41)) && (!r_phi37)) && (!r_phi40)) && (!r_phi34)) && (!r_phi38)) && (!r_phi35)) && (!r_phi39)) && (!r_phi36)) && ((((((((((((*((unsigned long*)(&r_j))) >= 10) || (r_val10 >= 10)) || (r_val8 >= 10)) || (!(r_call9.field1 || (r_val11 >= 1)))) || (!((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val16 >= 10)) || (r_val14 >= 10)) || (r_val18 >= r_val17)) || (r_val12 >= 10)))) || (!((!r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)))) || (!(((((((r_val16 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val14 >= 10)) || (r_val12 >= 10)))) || (!(((((r_call9.field1 || (r_val11 < 1)) || (r_val13 >= 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)))) || (!(((((((r_val14 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)))) || (!((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || (!r_call15.field1)) || (r_val14 >= 10)) || (r_val12 >= 10)))) || (!((r_call9.field1 || (r_val12 < 10)) || (r_val11 < 1))))) {
    sassert(0);
  }
  if ((((((((((((((int)r_x) >= 7) && (!r_phi33)) && (!r_phi41)) && (!r_phi37)) && (!r_phi40)) && (!r_phi34)) && (!r_phi38)) && (!r_phi35)) && (!r_phi39)) && r_phi42) && (!r_phi36)) && ((((((((((((*((unsigned long*)(&r_j))) >= 10) || (r_val10 >= 10)) || (r_val8 >= 10)) || (!(r_call9.field1 || (r_val11 >= 1)))) || (!(((!r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!(((r_call9.field1 || (r_val11 < 1)) || (r_val13 >= 1)) || (r_val12 >= 10)))) || (!((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val16 >= 10)) || (r_val14 >= 10)) || (r_val18 >= r_val17)) || (r_val12 >= 10)))) || (!(((((r_val14 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || (r_val12 >= 10)))) || (!(((((((r_val16 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val14 >= 10)) || (r_val12 >= 10)))) || (!((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || (!r_call15.field1)) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)))) || (!((r_call9.field1 || (r_val12 < 10)) || (r_val11 < 1))))) {
    sassert(0);
  }
  if (((((((((((((int)r_x) >= 7) && (!r_phi33)) && (!r_phi37)) && (!r_phi40)) && (!r_phi34)) && (!r_phi38)) && (!r_phi35)) && (!r_phi39)) && (!r_phi36)) && r_phi41) && ((((((((((((*((unsigned long*)(&r_j))) >= 10) || (r_val8 >= 10)) || (!(r_call9.field1 || (r_val11 >= 1)))) || (!(((!r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!((r_val10 < 10) || r_call9.field1))) || (!((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || (!r_call15.field1)) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)))) || (!(((((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val16 >= 10)) || (r_val14 >= 10)) || (r_val18 >= r_val17)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((r_call9.field1 || (r_val12 < 10)) || (r_val11 < 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((((((((r_val16 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((r_call9.field1 || (r_val11 < 1)) || (r_val13 >= 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)))) || (!(((((((r_val14 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10))))) {
    sassert(0);
  }
  if ((((((((((((int)r_x) >= 7) && (!r_phi33)) && (!r_phi37)) && (!r_phi34)) && (!r_phi38)) && r_phi40) && (!r_phi35)) && (!r_phi39)) && (!r_phi36)) && ((((((((((((*((unsigned long*)(&r_j))) >= 10) || (r_val8 >= 10)) || (!(r_call9.field1 || (r_val11 >= 1)))) || (!(((!r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!((((((r_call9.field1 || (r_val11 < 1)) || (r_val13 >= 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((r_val10 < 10) || r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || (!r_call15.field1)) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)))) || (!(((((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val16 >= 10)) || (r_val14 >= 10)) || (r_val18 >= r_val17)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((r_call9.field1 || (r_val12 < 10)) || (r_val11 < 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((((((((r_val16 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((((r_val14 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10))))) {
    sassert(0);
  }
  if (((((((((((int)r_x) >= 7) && (!r_phi33)) && (!r_phi37)) && (!r_phi34)) && (!r_phi38)) && (!r_phi35)) && (!r_phi36)) && r_phi39) && ((((((((((((*((unsigned long*)(&r_j))) >= 10) || (r_val8 >= 10)) || (!(r_call9.field1 || (r_val11 >= 1)))) || (!(((!r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!((((((r_call9.field1 || (r_val11 < 1)) || (r_val13 >= 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((r_val10 < 10) || r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || (!r_call15.field1)) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)))) || (!(((((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val16 >= 10)) || (r_val14 >= 10)) || (r_val18 >= r_val17)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((r_call9.field1 || (r_val12 < 10)) || (r_val11 < 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((((((((r_val16 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((((r_val14 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10))))) {
    sassert(0);
  }
  if ((((((((((int)r_x) >= 7) && (!r_phi33)) && (!r_phi37)) && (!r_phi34)) && (!r_phi35)) && r_phi38) && (!r_phi36)) && ((((((((((((*((unsigned long*)(&r_j))) >= 10) || (r_val8 >= 10)) || (!(((!r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || (!r_call15.field1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((r_val10 < 10) || r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!(((((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val16 >= 10)) || (r_val14 >= 10)) || (r_val18 >= r_val17)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((r_call9.field1 || (r_val12 < 10)) || (r_val11 < 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((r_call9.field1 || (r_val11 >= 1)) || ((*((unsigned long*)(&r_j))) >= 10)))) || (!((((((((((r_val16 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((r_call9.field1 || (r_val11 < 1)) || (r_val13 >= 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)))) || (!(((((((r_val14 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10))))) {
    sassert(0);
  }
  if (((((((((int)r_x) >= 7) && (!r_phi33)) && (!r_phi34)) && (!r_phi35)) && (!r_phi36)) && r_phi37) && ((((((((((((*((unsigned long*)(&r_j))) >= 10) || (r_val8 >= 10)) || (!(((r_call9.field1 || (r_val11 >= 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)))) || (!((((r_call9.field1 || (r_val12 < 10)) || (r_val11 < 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)))) || (!(((!r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!((((((r_call9.field1 || (r_val11 < 1)) || (r_val13 >= 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || (!r_call15.field1)) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val16 >= 10)) || (r_val14 >= 10)) || (r_val18 >= r_val17)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((r_val10 < 10) || r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)))) || (!((((((((((r_val16 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((((r_val14 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10))))) {
    sassert(0);
  }
  if ((((((((int)r_x) >= 7) && (!r_phi33)) && (!r_phi34)) && r_phi36) && (!r_phi35)) && ((((((((((((*((unsigned long*)(&r_j))) >= 10) || (!(((r_call9.field1 || (r_val11 >= 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)))) || (!(((!r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!((((((r_call9.field1 || (r_val11 < 1)) || (r_val13 >= 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((r_val8 < 10) || ((*((unsigned long*)(&r_j))) >= 10)))) || (!((((r_val10 < 10) || r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!(((((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val16 >= 10)) || (r_val14 >= 10)) || (r_val18 >= r_val17)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((r_call9.field1 || (r_val12 < 10)) || (r_val11 < 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || (!r_call15.field1)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((((((((r_val16 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((((r_val14 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10))))) {
    sassert(0);
  }
  if (((((((int)r_x) >= 7) && (!r_phi33)) && r_phi35) && (!r_phi34)) && ((((((((((((*((unsigned long*)(&r_j))) >= 10) || (!(((!r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || (!r_call15.field1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((((r_call9.field1 || (r_val11 < 1)) || (r_val13 >= 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((r_val8 < 10) || ((*((unsigned long*)(&r_j))) >= 10)))) || (!((((r_val10 < 10) || r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!((((r_call9.field1 || (r_val11 >= 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val16 >= 10)) || (r_val14 >= 10)) || (r_val18 >= r_val17)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((r_call9.field1 || (r_val12 < 10)) || (r_val11 < 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((((((((r_val16 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((((r_val14 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10))))) {
    sassert(0);
  }
  if ((((((int)r_x) >= 7) && (!r_phi33)) && r_phi34) && ((((((((((((*((unsigned long*)(&r_j))) >= 10) || (r_val8 >= 10)) || (!(((!r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!((((((r_call9.field1 || (r_val11 < 1)) || (r_val13 >= 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((r_val10 < 10) || r_call9.field1) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val8 >= 10)))) || (!(((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || (!r_call15.field1)) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((r_call9.field1 || (r_val11 >= 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val16 >= 10)) || (r_val14 >= 10)) || (r_val18 >= r_val17)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((r_call9.field1 || (r_val12 < 10)) || (r_val11 < 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((((((((r_val16 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((((r_val14 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10))))) {
    sassert(0);
  }
  if (((int)r_x) < 7) {
    (*((unsigned long*)(&r_j_var7))) = 0;
    int r_break_flag1 = 0;
    while (1 && (!r_break_flag1)) {
      r_phi55 = 0;
      r_phi54 = 0;
      r_phi53 = 0;
      r_phi52 = 0;
      r_phi51 = 0;
      r_phi50 = 0;
      r_phi49 = 0;
      r_phi48 = 1;
      r_phi47 = 0;
      r_phi46 = 0;
      r_phi45 = 0;
      r_phi44 = 0;
      r_phi43 = 0;
      if ((*((unsigned long*)(&r_j_var7))) >= 10) {
        r_break_flag1 = 1;
      } else {
        r_val19 = (*((unsigned long*)(&r_j_var7)));
        r_phi55 = 0;
        r_phi54 = 0;
        r_phi53 = 0;
        r_phi52 = 0;
        r_phi51 = 0;
        r_phi50 = 0;
        r_phi49 = 1;
        r_phi48 = 0;
        r_phi47 = r_val19;
        r_phi46 = 0;
        r_phi45 = 0;
        r_phi44 = 0;
        r_phi43 = 0;
      }
      if (!r_break_flag1) {
        if (((*((unsigned long*)(&r_j_var7))) < 10) && (r_val19 >= 10)) {
          r_break_flag1 = 1;
        }
        if (!r_break_flag1) {
          if (((*((unsigned long*)(&r_j_var7))) < 10) && (r_val19 < 10)) {
            r_call20 = llvm_sadd_with_overflow_i32(((unsigned int*)r_a)[r_val19], r_k);
            r_phi55 = 0;
            r_phi54 = 0;
            r_phi53 = 0;
            r_phi52 = 0;
            r_phi51 = 0;
            r_phi50 = 1;
            r_phi49 = 0;
            r_phi48 = 0;
            r_phi47 = r_val19;
            r_phi46 = 0;
            r_phi45 = 0;
            r_phi44 = 0;
            r_phi43 = 0;
          }
          if ((r_call20.field1 && ((*((unsigned long*)(&r_j_var7))) < 10)) && (r_val19 < 10)) {
            r_break_flag1 = 1;
          }
          if (!r_break_flag1) {
            if (((!r_call20.field1) && ((*((unsigned long*)(&r_j_var7))) < 10)) && (r_val19 < 10)) {
              r_val21 = (*((unsigned long*)(&r_j_var7)));
              r_phi55 = 0;
              r_phi54 = 0;
              r_phi53 = 0;
              r_phi52 = 0;
              r_phi51 = 1;
              r_phi50 = 0;
              r_phi49 = 0;
              r_phi48 = 0;
              r_phi47 = r_val19;
              r_phi46 = r_val21;
              r_phi45 = 0;
              r_phi44 = 0;
              r_phi43 = 0;
            }
            if ((((!r_call20.field1) && ((*((unsigned long*)(&r_j_var7))) < 10)) && (r_val19 < 10)) && (r_val21 >= 10)) {
              r_break_flag1 = 1;
            }
            if (!r_break_flag1) {
              if ((((r_val21 < 10) && (!r_call20.field1)) && ((*((unsigned long*)(&r_j_var7))) < 10)) && (r_val19 < 10)) {
                ((unsigned int*)r_a)[r_val21] = r_call20.field0;
                r_val22 = (*((unsigned long*)(&r_j_var7)));
                r_phi55 = 0;
                r_phi54 = 0;
                r_phi53 = 0;
                r_phi52 = 1;
                r_phi51 = 0;
                r_phi50 = 0;
                r_phi49 = 0;
                r_phi48 = 0;
                r_phi47 = r_val19;
                r_phi46 = r_val21;
                r_phi45 = r_val22;
                r_phi44 = 0;
                r_phi43 = 0;
              }
              if (((((r_val21 < 10) && (!r_call20.field1)) && ((*((unsigned long*)(&r_j_var7))) < 10)) && (r_val22 >= 10)) && (r_val19 < 10)) {
                r_break_flag1 = 1;
              }
              if (!r_break_flag1) {
                if (((((r_val21 < 10) && (!r_call20.field1)) && ((*((unsigned long*)(&r_j_var7))) < 10)) && (r_val19 < 10)) && (r_val22 < 10)) {
                  r_val23 = (*((unsigned long*)(&r_j_var7)));
                  r_phi55 = 0;
                  r_phi54 = 0;
                  r_phi53 = 1;
                  r_phi52 = 0;
                  r_phi51 = 0;
                  r_phi50 = 0;
                  r_phi49 = 0;
                  r_phi48 = 0;
                  r_phi47 = r_val19;
                  r_phi46 = r_val21;
                  r_phi45 = r_val22;
                  r_phi44 = r_val23;
                  r_phi43 = 0;
                }
                if ((((((r_val21 < 10) && (!r_call20.field1)) && ((*((unsigned long*)(&r_j_var7))) < 10)) && (r_val19 < 10)) && (r_val23 >= 10)) && (r_val22 < 10)) {
                  r_break_flag1 = 1;
                }
                if (!r_break_flag1) {
                  if ((((((r_val21 < 10) && (!r_call20.field1)) && ((*((unsigned long*)(&r_j_var7))) < 10)) && (r_val23 < 10)) && (r_val19 < 10)) && (r_val22 < 10)) {
                    r_call24 = llvm_smul_with_overflow_i32(((unsigned int*)r_a)[r_val22], ((unsigned int*)r_c)[r_val23]);
                    r_phi55 = 0;
                    r_phi54 = 1;
                    r_phi53 = 0;
                    r_phi52 = 0;
                    r_phi51 = 0;
                    r_phi50 = 0;
                    r_phi49 = 0;
                    r_phi48 = 0;
                    r_phi47 = r_val19;
                    r_phi46 = r_val21;
                    r_phi45 = r_val22;
                    r_phi44 = r_val23;
                    r_phi43 = 0;
                  }
                  if (((((((r_val21 < 10) && (!r_call20.field1)) && ((*((unsigned long*)(&r_j_var7))) < 10)) && r_call24.field1) && (r_val23 < 10)) && (r_val19 < 10)) && (r_val22 < 10)) {
                    r_break_flag1 = 1;
                  }
                  if (!r_break_flag1) {
                    if (((((((r_val21 < 10) && (!r_call20.field1)) && ((*((unsigned long*)(&r_j_var7))) < 10)) && (r_val23 < 10)) && (r_val19 < 10)) && (!r_call24.field1)) && (r_val22 < 10)) {
                      r_val25 = (*((unsigned long*)(&r_j_var7)));
                      r_phi55 = 1;
                      r_phi54 = 0;
                      r_phi53 = 0;
                      r_phi52 = 0;
                      r_phi51 = 0;
                      r_phi50 = 0;
                      r_phi49 = 0;
                      r_phi48 = 0;
                      r_phi47 = r_val19;
                      r_phi46 = r_val21;
                      r_phi45 = r_val22;
                      r_phi44 = r_val23;
                      r_phi43 = r_val25;
                    }
                    if ((((((((r_val21 < 10) && (!r_call20.field1)) && ((*((unsigned long*)(&r_j_var7))) < 10)) && (r_val25 >= 10)) && (r_val23 < 10)) && (r_val19 < 10)) && (!r_call24.field1)) && (r_val22 < 10)) {
                      r_break_flag1 = 1;
                    }
                    if (!r_break_flag1) {
                      if ((((((((r_val21 < 10) && (!r_call20.field1)) && ((*((unsigned long*)(&r_j_var7))) < 10)) && (r_val23 < 10)) && (r_val25 < 10)) && (r_val19 < 10)) && (!r_call24.field1)) && (r_val22 < 10)) {
                        ((unsigned int*)r_b)[r_val25] = r_call24.field0;
                        r_val26 = (*((unsigned long*)(&r_j_var7)));
                        r_val27 = (r_val26 + 1);
                        r_phi55 = 0;
                        r_phi54 = 0;
                        r_phi53 = 0;
                        r_phi52 = 0;
                        r_phi51 = 0;
                        r_phi50 = 0;
                        r_phi49 = 0;
                        r_phi48 = 0;
                        r_phi47 = r_val19;
                        r_phi46 = r_val21;
                        r_phi45 = r_val22;
                        r_phi44 = r_val23;
                        r_phi43 = r_val25;
                      }
                      if (((((((((r_val21 < 10) && (!r_call20.field1)) && ((*((unsigned long*)(&r_j_var7))) < 10)) && (r_val23 < 10)) && (r_val25 < 10)) && (r_val27 < r_val26)) && (r_val19 < 10)) && (!r_call24.field1)) && (r_val22 < 10)) {
                        r_break_flag1 = 1;
                      }
                      if (!r_break_flag1) {
                        if (((((((((r_val21 < 10) && (!r_call20.field1)) && ((*((unsigned long*)(&r_j_var7))) < 10)) && (r_val23 < 10)) && (r_val25 < 10)) && (r_val27 >= r_val26)) && (r_val19 < 10)) && (!r_call24.field1)) && (r_val22 < 10)) {
                          (*((unsigned long*)(&r_j_var7))) = r_val27;
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }
  if ((((((((((((int)r_x) < 7) && (!r_phi50)) && (!r_phi48)) && (!r_phi51)) && (!r_phi52)) && (!r_phi49)) && (!r_phi53)) && (!r_phi54)) && (!r_phi55)) && ((((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 >= 10)) || (r_val22 >= 10)) || (r_val27 < r_val26)) || (r_val23 >= 10)) || (r_val19 >= 10)) || (r_val21 >= 10))) {
    sassert(0);
  }
  if ((((((((((((int)r_x) < 7) && (!r_phi50)) && (!r_phi48)) && (!r_phi51)) && (!r_phi52)) && (!r_phi49)) && (!r_phi53)) && (!r_phi54)) && r_phi55) && ((((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 >= 10)) || (r_val22 >= 10)) || (r_val27 < r_val26)) || (r_val23 >= 10)) || (r_val19 >= 10)) || (r_val21 >= 10))) {
    sassert(0);
  }
  if (((((((((((int)r_x) < 7) && (!r_phi50)) && (!r_phi48)) && (!r_phi51)) && (!r_phi52)) && (!r_phi49)) && (!r_phi53)) && ((((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val22 >= 10)) || (r_val23 >= 10)) || (r_val19 >= 10)) || (r_val21 >= 10)) || (!(((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 >= 10)) || (r_val22 >= 10)) || (r_val27 >= r_val26)) || (r_val23 >= 10)) || (r_val19 >= 10)))) || (!((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 < 10)) || (r_val22 >= 10)) || (r_val23 >= 10)) || (r_val19 >= 10))))) && r_phi54) {
    sassert(0);
  }
  if ((((((((((int)r_x) < 7) && (!r_phi50)) && (!r_phi48)) && (!r_phi51)) && (!r_phi52)) && (!r_phi49)) && ((((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val22 >= 10)) || (r_val23 >= 10)) || (r_val19 >= 10)) || (r_val21 >= 10)) || (!(((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 >= 10)) || (r_val22 >= 10)) || (r_val27 >= r_val26)) || (r_val23 >= 10)) || (r_val19 >= 10)))) || (!((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 < 10)) || (r_val22 >= 10)) || (r_val23 >= 10)) || (r_val19 >= 10))))) && r_phi53) {
    sassert(0);
  }
  if (((((((((int)r_x) < 7) && r_phi52) && (!r_phi50)) && (!r_phi48)) && (!r_phi51)) && (!r_phi49)) && ((((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val22 >= 10)) || (r_val23 >= 10)) || (r_val19 >= 10)) || (r_val21 >= 10)) || (!(((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 >= 10)) || (r_val22 >= 10)) || (r_val27 >= r_val26)) || (r_val23 >= 10)) || (r_val19 >= 10)))) || (!((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 < 10)) || (r_val22 >= 10)) || (r_val23 >= 10)) || (r_val19 >= 10))))) {
    sassert(0);
  }
  if ((((((((int)r_x) < 7) && (!r_phi50)) && (!r_phi48)) && (!r_phi49)) && r_phi51) && ((((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (r_val22 >= 10)) || (r_val23 >= 10)) || (!(((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (r_val22 >= 10)) || (!r_call24.field1)) || (r_val23 >= 10)) || (r_val19 >= 10)))) || (r_val19 >= 10)) || (r_val21 >= 10)) || (!(((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 >= 10)) || (r_val22 >= 10)) || (r_val27 >= r_val26)) || (r_val23 >= 10)) || (r_val19 >= 10)))) || (!((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 < 10)) || (r_val22 >= 10)) || (r_val23 >= 10)) || (r_val19 >= 10))))) {
    sassert(0);
  }
  if (((((((int)r_x) < 7) && ((((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (!((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (r_val23 < 10)) || (r_val22 >= 10)) || (r_val19 >= 10)))) || (!(((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (r_val22 >= 10)) || (!r_call24.field1)) || (r_val23 >= 10)) || (r_val19 >= 10)))) || (r_val19 >= 10)) || (r_val21 >= 10)) || (!(((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (r_val22 < 10)) || (r_val19 >= 10)))) || (!((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 < 10)) || (r_val22 >= 10)) || (r_val23 >= 10)) || (r_val19 >= 10)))) || (!((((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 >= 10)) || (r_val22 >= 10)) || (r_val27 >= r_val26)) || (r_val23 >= 10)) || (r_val19 >= 10)) || (r_val21 >= 10))))) && r_phi50) && (!r_phi48)) && (!r_phi49)) {
    sassert(0);
  }
  if ((((((int)r_x) < 7) && (!r_phi48)) && r_phi49) && ((((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (!((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (r_val23 < 10)) || (r_val22 >= 10)) || (r_val19 >= 10)))) || (r_val19 >= 10)) || (r_val21 >= 10)) || (!(((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 >= 10)) || (r_val22 >= 10)) || (r_val27 >= r_val26)) || (r_val23 >= 10)) || (r_val19 >= 10)))) || (!(((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (r_val22 < 10)) || (r_val19 >= 10)))) || (!((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (r_val22 >= 10)) || (!r_call24.field1)) || (r_val23 >= 10)))) || (!(((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 < 10)) || (r_val22 >= 10)) || (r_val23 >= 10)) || (r_val19 >= 10)) || (r_val21 >= 10))))) {
    sassert(0);
  }
  if ((!(((((int)r_x) >= 7) || (!r_phi48)) || (!((((((((((*((unsigned long*)(&r_j_var7))) >= 10) || (!((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (r_val22 >= 10)) || (!r_call24.field1)) || (r_val23 >= 10)) || (r_val19 >= 10)) || (r_val21 >= 10)))) || (r_val19 >= 10)) || (!(((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (r_val23 < 10)) || (r_val22 >= 10)) || (r_val19 >= 10)) || (r_val21 >= 10)))) || (!(((!r_call20.field1) || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (r_val19 >= 10)))) || (!(((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 < 10)) || (r_val22 >= 10)) || (r_val23 >= 10)) || (r_val19 >= 10)) || (r_val21 >= 10)))) || (!((((r_val21 < 10) || r_call20.field1) || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (r_val19 >= 10)))) || (!((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || (r_val22 < 10)) || (r_val19 >= 10)) || (r_val21 >= 10)))) || (!((((((((r_call20.field1 || ((*((unsigned long*)(&r_j_var7))) >= 10)) || r_call24.field1) || (r_val25 >= 10)) || (r_val22 >= 10)) || (r_val27 >= r_val26)) || (r_val23 >= 10)) || (r_val19 >= 10)) || (r_val21 >= 10))))))) || (!(((((int)r_x) < 7) || (!r_phi33)) || (!((((((((((r_call9.field1 || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)) || (!((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || (!r_call15.field1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((((r_call9.field1 || (r_val11 < 1)) || (r_val13 >= 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((r_call9.field1 || (r_val11 >= 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((((((r_val14 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((((((((r_val13 < 1) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val16 >= 10)) || (r_val14 >= 10)) || (r_val18 >= r_val17)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!(((((r_call9.field1 || (r_val12 < 10)) || (r_val11 < 1)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))) || (!((((((((((r_val16 < 10) || (r_val13 < 1)) || r_call9.field1) || (r_val11 < 1)) || r_call15.field1) || (r_val14 >= 10)) || (r_val12 >= 10)) || ((*((unsigned long*)(&r_j))) >= 10)) || (r_val10 >= 10)) || (r_val8 >= 10)))))))) {
  }
  int _j = 0;
  while (_j < 10) {
    sassert((l_a[_j] == ((unsigned int*)r_a)[_j]) && ((l_b[_j] == ((unsigned int*)r_b)[_j]) && (l_c[_j] == ((unsigned int*)r_c)[_j])));
    _j = (_j + 1);
  }
}