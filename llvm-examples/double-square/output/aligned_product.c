/*@ assigns \nothing; */
int arb_int();
/*@ assigns \nothing;
    ensures cond != 0; */
void assume(int cond);
/*@ requires cond != 0;
    assigns \nothing; */
void sassert(int cond);
void right(int x);
struct literal_struct_0 { int field0; char field1; } ;
struct literal_struct_0 llvm_smul_with_overflow_i32(int arg0, int arg1);
void _RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_mul_overflow(void* arg0);
struct literal_struct_0 llvm_ssub_with_overflow_i32(int arg0, int arg1);
void _RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_sub_overflow(void* arg0);
struct literal_struct_0 llvm_sadd_with_overflow_i32(int arg0, int arg1);
void _RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_add_overflow(void* arg0);
char alloc_0a26641f01b909b1bcb4846ddacf2dea[37] = "llvm-examples/double-square/right.rs\000";
struct literal_struct_1 { void* field0; char field1[16]; } ;
struct literal_struct_1 alloc_4c064889032aecdd7eb938f0d2b843a2 = {"llvm-examples/double-square/right.rs", "$\000\000\000\000\000\000\000\003\000\000\000\021\000\000\000"};
struct literal_struct_1 alloc_a67e29adf6a66efea0f5854ca0e759d3 = {"llvm-examples/double-square/right.rs", "$\000\000\000\000\000\000\000\006\000\000\000\r\000\000\000"};
struct literal_struct_1 alloc_23096a9f68e7ede8cb6db28b098d0be3 = {"llvm-examples/double-square/right.rs", "$\000\000\000\000\000\000\000\a\000\000\000\r\000\000\000"};

void main() {
  int l_x = arb_int();
  int r_x = arb_int();
  assume(l_x == r_x);
  int l_z = 0;
  int l_y = 0;
  l_z = (2 * l_x);
  char r_x_var0[4];
  char r_y[4];
  char r_z[4];
  struct literal_struct_0 r_call3;
  struct literal_struct_0 r_call4;
  struct literal_struct_0 r_call5;
  char r_phi6;
  char r_phi7;
  (*((unsigned int*)(&r_x_var0))) = r_x;
  r_call3 = llvm_smul_with_overflow_i32(2, r_x);
  if (!r_call3.field1) {
    (*((unsigned int*)(&r_z))) = r_call3.field0;
    (*((unsigned int*)(&r_y))) = 0;
    int r_break_flag0 = 0;
    while ((l_z > 0) && (1 && (!r_break_flag0))) {
      l_z = (l_z - 1);
      l_y = (l_y + l_x);
      r_phi7 = 0;
      r_phi6 = 1;
      if (((int)(*((unsigned int*)(&r_z)))) <= 0) {
        r_break_flag0 = 1;
      } else {
        r_call4 = llvm_ssub_with_overflow_i32(*((unsigned int*)(&r_z)), 1);
        r_phi7 = 1;
        r_phi6 = 0;
      }
      if (!r_break_flag0) {
        if ((((int)(*((unsigned int*)(&r_z)))) > 0) && r_call4.field1) {
          r_break_flag0 = 1;
        }
        if (!r_break_flag0) {
          if ((((int)(*((unsigned int*)(&r_z)))) > 0) && (!r_call4.field1)) {
            (*((unsigned int*)(&r_z))) = r_call4.field0;
            r_call5 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_y)), r_x);
            r_phi7 = 0;
            r_phi6 = 0;
          }
          if (((((int)(*((unsigned int*)(&r_z)))) > 0) && (!r_call4.field1)) && r_call5.field1) {
            r_break_flag0 = 1;
          }
          if (!r_break_flag0) {
            if (((((int)(*((unsigned int*)(&r_z)))) > 0) && (!r_call4.field1)) && (!r_call5.field1)) {
              (*((unsigned int*)(&r_y))) = r_call5.field0;
            }
          }
        }
      }
    }
    if (l_z > 0) {
      while (l_z > 0) {
        assume(!(1 && (!r_break_flag0)));
        l_z = (l_z - 1);
        l_y = (l_y + l_x);
      }
    }
    if (1 && (!r_break_flag0)) {
      while (1 && (!r_break_flag0)) {
        assume(!(l_z > 0));
        r_phi7 = 0;
        r_phi6 = 1;
        if (((int)(*((unsigned int*)(&r_z)))) <= 0) {
          r_break_flag0 = 1;
        } else {
          r_call4 = llvm_ssub_with_overflow_i32(*((unsigned int*)(&r_z)), 1);
          r_phi7 = 1;
          r_phi6 = 0;
        }
        if (!r_break_flag0) {
          if ((((int)(*((unsigned int*)(&r_z)))) > 0) && r_call4.field1) {
            r_break_flag0 = 1;
          }
          if (!r_break_flag0) {
            if ((((int)(*((unsigned int*)(&r_z)))) > 0) && (!r_call4.field1)) {
              (*((unsigned int*)(&r_z))) = r_call4.field0;
              r_call5 = llvm_sadd_with_overflow_i32(*((unsigned int*)(&r_y)), r_x);
              r_phi7 = 0;
              r_phi6 = 0;
            }
            if (((((int)(*((unsigned int*)(&r_z)))) > 0) && (!r_call4.field1)) && r_call5.field1) {
              r_break_flag0 = 1;
            }
            if (!r_break_flag0) {
              if (((((int)(*((unsigned int*)(&r_z)))) > 0) && (!r_call4.field1)) && (!r_call5.field1)) {
                (*((unsigned int*)(&r_y))) = r_call5.field0;
              }
            }
          }
        }
      }
    }
  } else {
    while (l_z > 0) {
      l_z = (l_z - 1);
      l_y = (l_y + l_x);
    }
  }
  if ((((!r_call3.field1) && (!r_phi6)) && (((((int)(*((unsigned int*)(&r_z)))) <= 0) || r_call4.field1) || r_call5.field1)) && (!r_phi7)) {
    sassert(0);
  }
  if ((((!r_call3.field1) && (!r_phi6)) && r_phi7) && (((((int)(*((unsigned int*)(&r_z)))) <= 0) || r_call4.field1) || r_call5.field1)) {
    sassert(0);
  }
  if (((!r_call3.field1) && r_phi6) && (((((int)(*((unsigned int*)(&r_z)))) <= 0) || r_call4.field1) || r_call5.field1)) {
  }
  if (r_call3.field1) {
    sassert(0);
  }
  sassert(l_y == (*((unsigned int*)(&r_y))));
}