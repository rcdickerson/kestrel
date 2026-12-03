/*@ assigns \nothing; */
int arb_int();
/*@ assigns \nothing;
    ensures cond != 0; */
void assume(int cond);
/*@ requires cond != 0;
    assigns \nothing; */
void sassert(int cond);
const float epsilon = 0.01;
void right(void* a);
void _RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_add_overflow(void* arg0);
void _RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_sub_overflow(void* arg0);
void _RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(long arg0, long arg1, void* arg2);
char alloc_ea4d054be0d9a3464770d70d8a04499f[34] = "llvm-examples/bubblesort/right.rs\000";
struct literal_struct_0 { void* field0; char field1[16]; } ;
struct literal_struct_0 alloc_34f116951b3139e0475b22d64721cd95 = {"llvm-examples/bubblesort/right.rs", "!\000\000\000\000\000\000\000\017\000\000\000\r\000\000\000"};
struct literal_struct_0 alloc_be3df31bfac85ed52922cd5732d661a4 = {"llvm-examples/bubblesort/right.rs", "!\000\000\000\000\000\000\000\b\000\000\000\022\000\000\000"};
struct literal_struct_0 alloc_d10824f57abd82b96f74d8a998900e37 = {"llvm-examples/bubblesort/right.rs", "!\000\000\000\000\000\000\000\b\000\000\000\020\000\000\000"};
struct literal_struct_0 alloc_c1472aaa99a0c9e01c4370a339afe9b1 = {"llvm-examples/bubblesort/right.rs", "!\000\000\000\000\000\000\000\b\000\000\000\033\000\000\000"};
struct literal_struct_0 alloc_b306f3c5835633be8c030b2750cb09fc = {"llvm-examples/bubblesort/right.rs", "!\000\000\000\000\000\000\000\t\000\000\000\034\000\000\000"};
struct literal_struct_0 alloc_4f931d104c31d01a560c19bd84f5d18a = {"llvm-examples/bubblesort/right.rs", "!\000\000\000\000\000\000\000\n\000\000\000\032\000\000\000"};
struct literal_struct_0 alloc_a026c78e675b1169ca6570e96453f0ba = {"llvm-examples/bubblesort/right.rs", "!\000\000\000\000\000\000\000\n\000\000\000\030\000\000\000"};
struct literal_struct_0 alloc_991cfbf1566089e55fc7fedefbf4d17b = {"llvm-examples/bubblesort/right.rs", "!\000\000\000\000\000\000\000\n\000\000\000\021\000\000\000"};
struct literal_struct_0 alloc_fdc502087845ea559e5dc1b3482c0afa = {"llvm-examples/bubblesort/right.rs", "!\000\000\000\000\000\000\000\v\000\000\000\023\000\000\000"};
struct literal_struct_0 alloc_a660e85f91318953292432dd99f84179 = {"llvm-examples/bubblesort/right.rs", "!\000\000\000\000\000\000\000\v\000\000\000\021\000\000\000"};
struct literal_struct_0 alloc_67f55a38de7b934450274c42c32973d8 = {"llvm-examples/bubblesort/right.rs", "!\000\000\000\000\000\000\000\r\000\000\000\021\000\000\000"};

void main() {
  float l_a[10];
  void* r_a;
  int _i = 1;
  while (_i < 10) {
    assume(((l_a[_i] >= ((float*)r_a)[_i]) || ((((float*)r_a)[_i] - l_a[_i]) < epsilon)) && ((l_a[_i] < ((float*)r_a)[_i]) || ((l_a[_i] - ((float*)r_a)[_i]) < epsilon)));
    _i = (_i + 1);
  }
  int l_i = 0;
  char r_temp[4];
  char r_n[8];
  char r_a_var2[8];
  char r_j[8];
  char r_i[8];
  long r_val5;
  long r_val6;
  long r_val7;
  long r_val8;
  long r_val9;
  long r_val10;
  long r_val11;
  float r_val12;
  long r_val13;
  long r_val14;
  long r_val15;
  long r_val16;
  long r_val17;
  long r_phi18;
  long r_phi19;
  long r_phi20;
  long r_phi21;
  long r_phi22;
  long r_phi23;
  char r_phi24;
  char r_phi25;
  char r_phi26;
  char r_phi27;
  char r_phi28;
  char r_phi29;
  char r_phi30;
  char r_phi31;
  char r_phi32;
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
  char r_phi43;
  char r_phi44;
  char r_phi45;
  long r_phi46;
  long r_phi47;
  long r_phi48;
  long r_phi49;
  long r_phi50;
  long r_phi51;
  char r_phi52;
  (*((void**)(&r_a_var2))) = r_a;
  (*((unsigned long*)(&r_n))) = 10;
  (*((unsigned long*)(&r_i))) = 0;
  int r_break_flag0 = 0;
  while ((l_i < 10) && (1 && (!r_break_flag0))) {
    int l_j = (10 - 1);
    while (l_j > l_i) {
      if (l_a[l_j - 1] > l_a[l_j]) {
        float l_temp = l_a[l_j];
        l_a[l_j] = l_a[l_j - 1];
        l_a[l_j - 1] = l_temp;
      }
      l_j = (l_j - 1);
    }
    l_i = (l_i + 1);
    r_phi34 = 0;
    r_phi33 = 0;
    r_phi32 = 0;
    r_phi31 = 0;
    r_phi30 = 0;
    r_phi29 = 0;
    r_phi28 = 0;
    r_phi27 = 0;
    r_phi26 = 0;
    r_phi25 = 0;
    r_phi24 = 1;
    r_phi23 = 0;
    r_phi22 = 0;
    r_phi21 = 0;
    r_phi20 = 0;
    r_phi19 = 0;
    r_phi18 = 0;
    if ((*((unsigned long*)(&r_i))) >= 10) {
      r_break_flag0 = 1;
    } else {
      (*((unsigned long*)(&r_j))) = 9;
      int r_break_flag1 = 0;
      while (1 && (!r_break_flag1)) {
        r_phi52 = 1;
        r_phi51 = 0;
        r_phi50 = 0;
        r_phi49 = 0;
        r_phi48 = 0;
        r_phi47 = 0;
        r_phi46 = 0;
        r_phi45 = 0;
        r_phi44 = 0;
        r_phi43 = 0;
        r_phi42 = 0;
        r_phi41 = 0;
        r_phi40 = 0;
        r_phi39 = 0;
        r_phi38 = 0;
        r_phi37 = 0;
        r_phi36 = 0;
        r_phi35 = 0;
        if ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i)))) {
          r_break_flag1 = 1;
        } else {
          r_val7 = (*((unsigned long*)(&r_j)));
          r_val8 = (r_val7 - 1);
          r_phi52 = 0;
          r_phi51 = 0;
          r_phi50 = 0;
          r_phi49 = 0;
          r_phi48 = 0;
          r_phi47 = 0;
          r_phi46 = r_val8;
          r_phi45 = 0;
          r_phi44 = 0;
          r_phi43 = 1;
          r_phi42 = 0;
          r_phi41 = 0;
          r_phi40 = 0;
          r_phi39 = 0;
          r_phi38 = 0;
          r_phi37 = 0;
          r_phi36 = 0;
          r_phi35 = 0;
        }
        if (!r_break_flag1) {
          if (((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 < 1)) {
            r_break_flag1 = 1;
          }
          if (!r_break_flag1) {
            if (((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) {
              r_phi52 = 0;
              r_phi51 = 0;
              r_phi50 = 0;
              r_phi49 = 0;
              r_phi48 = 0;
              r_phi47 = 0;
              r_phi46 = r_val8;
              r_phi45 = 0;
              r_phi44 = 0;
              r_phi43 = 0;
              r_phi42 = 1;
              r_phi41 = 0;
              r_phi40 = 0;
              r_phi39 = 0;
              r_phi38 = 0;
              r_phi37 = 0;
              r_phi36 = 0;
              r_phi35 = 0;
            }
            if ((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (r_val8 >= 10)) {
              r_break_flag1 = 1;
            }
            if (!r_break_flag1) {
              if ((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (r_val8 < 10)) {
                r_val9 = (*((unsigned long*)(&r_j)));
                r_phi52 = 0;
                r_phi51 = 0;
                r_phi50 = 0;
                r_phi49 = 0;
                r_phi48 = 0;
                r_phi47 = r_val9;
                r_phi46 = r_val8;
                r_phi45 = 0;
                r_phi44 = 0;
                r_phi43 = 0;
                r_phi42 = 0;
                r_phi41 = 1;
                r_phi40 = 0;
                r_phi39 = 0;
                r_phi38 = 0;
                r_phi37 = 0;
                r_phi36 = 0;
                r_phi35 = 0;
              }
              if (((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val9 >= 10)) && (r_val7 >= 1)) && (r_val8 < 10)) {
                r_break_flag1 = 1;
              }
              if (!r_break_flag1) {
                if ((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val8 < 10)) && (r_val9 < 10)) {
                  r_val11 = (*((unsigned long*)(&r_j)));
                  r_phi52 = 0;
                  r_phi51 = 0;
                  r_phi50 = 0;
                  r_phi49 = 0;
                  r_phi48 = r_val11;
                  r_phi47 = r_val9;
                  r_phi46 = r_val8;
                  r_phi45 = 0;
                  r_phi44 = 0;
                  r_phi43 = 0;
                  r_phi42 = 0;
                  r_phi41 = 0;
                  r_phi40 = 1;
                  r_phi39 = 0;
                  r_phi38 = 0;
                  r_phi37 = 0;
                  r_phi36 = 0;
                  r_phi35 = 0;
                }
                if (((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (r_val11 >= 10)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val8 < 10)) && (r_val9 < 10)) {
                  r_break_flag1 = 1;
                }
                if (!r_break_flag1) {
                  if (((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val8 < 10)) && (r_val9 < 10)) {
                    r_val12 = ((float*)r_a)[r_val11];
                    (*((float*)(&r_temp))) = r_val12;
                    r_val13 = (*((unsigned long*)(&r_j)));
                    r_val14 = (r_val13 - 1);
                    r_phi52 = 0;
                    r_phi51 = 0;
                    r_phi50 = 0;
                    r_phi49 = r_val14;
                    r_phi48 = r_val11;
                    r_phi47 = r_val9;
                    r_phi46 = r_val8;
                    r_phi45 = 0;
                    r_phi44 = 0;
                    r_phi43 = 0;
                    r_phi42 = 0;
                    r_phi41 = 0;
                    r_phi40 = 0;
                    r_phi39 = 1;
                    r_phi38 = 0;
                    r_phi37 = 0;
                    r_phi36 = 0;
                    r_phi35 = 0;
                  }
                  if ((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val8 < 10)) && (r_val13 < 1)) && (r_val9 < 10)) {
                    r_break_flag1 = 1;
                  }
                  if (!r_break_flag1) {
                    if ((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val8 < 10)) && (r_val9 < 10)) {
                      r_phi52 = 0;
                      r_phi51 = 0;
                      r_phi50 = 0;
                      r_phi49 = r_val14;
                      r_phi48 = r_val11;
                      r_phi47 = r_val9;
                      r_phi46 = r_val8;
                      r_phi45 = 0;
                      r_phi44 = 0;
                      r_phi43 = 0;
                      r_phi42 = 0;
                      r_phi41 = 0;
                      r_phi40 = 0;
                      r_phi39 = 0;
                      r_phi38 = 1;
                      r_phi37 = 0;
                      r_phi36 = 0;
                      r_phi35 = 0;
                    }
                    if (((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val8 < 10)) && (r_val9 < 10)) && (r_val14 >= 10)) {
                      r_break_flag1 = 1;
                    }
                    if (!r_break_flag1) {
                      if (((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) {
                        r_val15 = (*((unsigned long*)(&r_j)));
                        r_phi52 = 0;
                        r_phi51 = 0;
                        r_phi50 = r_val15;
                        r_phi49 = r_val14;
                        r_phi48 = r_val11;
                        r_phi47 = r_val9;
                        r_phi46 = r_val8;
                        r_phi45 = 0;
                        r_phi44 = 0;
                        r_phi43 = 0;
                        r_phi42 = 0;
                        r_phi41 = 0;
                        r_phi40 = 0;
                        r_phi39 = 0;
                        r_phi38 = 0;
                        r_phi37 = 1;
                        r_phi36 = 0;
                        r_phi35 = 0;
                      }
                      if ((((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val15 >= 10)) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) {
                        r_break_flag1 = 1;
                      }
                      if (!r_break_flag1) {
                        if ((((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val15 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) {
                          ((float*)r_a)[r_val15] = ((float*)r_a)[r_val14];
                          r_val16 = (*((unsigned long*)(&r_j)));
                          r_val17 = (r_val16 - 1);
                          r_phi52 = 0;
                          r_phi51 = r_val17;
                          r_phi50 = r_val15;
                          r_phi49 = r_val14;
                          r_phi48 = r_val11;
                          r_phi47 = r_val9;
                          r_phi46 = r_val8;
                          r_phi45 = 0;
                          r_phi44 = 0;
                          r_phi43 = 0;
                          r_phi42 = 0;
                          r_phi41 = 0;
                          r_phi40 = 0;
                          r_phi39 = 0;
                          r_phi38 = 0;
                          r_phi37 = 0;
                          r_phi36 = 1;
                          r_phi35 = 0;
                        }
                        if (((((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val15 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) && (r_val16 < 1)) {
                          r_break_flag1 = 1;
                        }
                        if (!r_break_flag1) {
                          if (((((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (r_val16 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val15 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) {
                            r_phi52 = 0;
                            r_phi51 = r_val17;
                            r_phi50 = r_val15;
                            r_phi49 = r_val14;
                            r_phi48 = r_val11;
                            r_phi47 = r_val9;
                            r_phi46 = r_val8;
                            r_phi45 = 0;
                            r_phi44 = 0;
                            r_phi43 = 0;
                            r_phi42 = 0;
                            r_phi41 = 0;
                            r_phi40 = 0;
                            r_phi39 = 0;
                            r_phi38 = 0;
                            r_phi37 = 0;
                            r_phi36 = 0;
                            r_phi35 = 1;
                          }
                          if ((((((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (r_val16 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val15 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) && (r_val17 >= 10)) {
                            r_break_flag1 = 1;
                          }
                          if (!r_break_flag1) {
                            if ((((((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (r_val16 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val15 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) && (r_val17 < 10)) {
                              ((float*)r_a)[r_val17] = r_val12;
                            }
                            if ((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (r_val8 < 10)) && (r_val9 < 10)) && ((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10))))) {
                              r_val10 = (*((unsigned long*)(&r_j)));
                              r_phi52 = 0;
                              r_phi51 = 0;
                              r_phi50 = 0;
                              r_phi49 = 0;
                              r_phi48 = 0;
                              r_phi47 = r_val9;
                              r_phi46 = r_val8;
                              r_phi45 = 0;
                              r_phi44 = 0;
                              r_phi43 = 0;
                              r_phi42 = 0;
                              r_phi41 = 0;
                              r_phi40 = 0;
                              r_phi39 = 0;
                              r_phi38 = 0;
                              r_phi37 = 0;
                              r_phi36 = 0;
                              r_phi35 = 0;
                            }
                            if (((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (r_val8 < 10)) && (r_val9 < 10)) && (r_val10 < 1)) && ((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10))))) {
                              r_break_flag1 = 1;
                            }
                            if (!r_break_flag1) {
                              if (((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (r_val8 < 10)) && (r_val10 >= 1)) && (r_val9 < 10)) && ((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10))))) {
                                (*((unsigned long*)(&r_j))) = (r_val10 - 1);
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
    if (!r_break_flag0) {
      if (((*((unsigned long*)(&r_i))) < 10) && ((((((((((((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i)))) || (!(((r_val7 < 1) || (r_val8 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((r_val7 < 1) || (r_val9 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((r_val7 >= 1) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))) {
        r_phi34 = r_phi35;
        r_phi33 = r_phi36;
        r_phi32 = r_phi37;
        r_phi31 = r_phi38;
        r_phi30 = r_phi39;
        r_phi29 = r_phi40;
        r_phi28 = r_phi41;
        r_phi27 = r_phi42;
        r_phi26 = r_phi43;
        r_phi25 = r_phi44;
        r_phi24 = r_phi45;
        r_phi23 = r_phi46;
        r_phi22 = r_phi47;
        r_phi21 = r_phi48;
        r_phi20 = r_phi49;
        r_phi19 = r_phi50;
        r_phi18 = r_phi51;
      }
      if ((((*((unsigned long*)(&r_i))) < 10) && (!r_phi52)) && ((((((((((((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i)))) || (!(((r_val7 < 1) || (r_val8 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((r_val7 < 1) || (r_val9 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((r_val7 >= 1) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))) {
        r_break_flag0 = 1;
      }
      if (!r_break_flag0) {
        if ((((*((unsigned long*)(&r_i))) < 10) && r_phi52) && (((((((((((r_val7 < 1) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (!(((r_val7 < 1) || (r_val9 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((r_val7 < 1) || (r_val8 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))) {
          r_val5 = (*((unsigned long*)(&r_i)));
          r_val6 = (r_val5 + 1);
          r_phi34 = 0;
          r_phi33 = 0;
          r_phi32 = 0;
          r_phi31 = 0;
          r_phi30 = 0;
          r_phi29 = 0;
          r_phi28 = 0;
          r_phi27 = 0;
          r_phi26 = 0;
          r_phi25 = 1;
          r_phi24 = 0;
          r_phi23 = 0;
          r_phi22 = 0;
          r_phi21 = 0;
          r_phi20 = 0;
          r_phi19 = 0;
          r_phi18 = 0;
        }
        if (((((*((unsigned long*)(&r_i))) < 10) && r_phi52) && (r_val6 < r_val5)) && (((((((((((r_val7 < 1) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (!(((r_val7 < 1) || (r_val9 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((r_val7 < 1) || (r_val8 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))) {
          r_break_flag0 = 1;
        }
        if (!r_break_flag0) {
          if (((((*((unsigned long*)(&r_i))) < 10) && (r_val6 >= r_val5)) && r_phi52) && (((((((((((r_val7 < 1) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (!(((r_val7 < 1) || (r_val9 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((r_val7 < 1) || (r_val8 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]))))) {
            (*((unsigned long*)(&r_i))) = r_val6;
          }
        }
      }
    }
  }
  if (l_i < 10) {
    while (l_i < 10) {
      assume(!(1 && (!r_break_flag0)));
      int l_j = (10 - 1);
      while (l_j > l_i) {
        if (l_a[l_j - 1] > l_a[l_j]) {
          float l_temp = l_a[l_j];
          l_a[l_j] = l_a[l_j - 1];
          l_a[l_j - 1] = l_temp;
        }
        l_j = (l_j - 1);
      }
      l_i = (l_i + 1);
    }
  }
  if (1 && (!r_break_flag0)) {
    while (1 && (!r_break_flag0)) {
      assume(!(l_i < 10));
      r_phi34 = 0;
      r_phi33 = 0;
      r_phi32 = 0;
      r_phi31 = 0;
      r_phi30 = 0;
      r_phi29 = 0;
      r_phi28 = 0;
      r_phi27 = 0;
      r_phi26 = 0;
      r_phi25 = 0;
      r_phi24 = 1;
      r_phi23 = 0;
      r_phi22 = 0;
      r_phi21 = 0;
      r_phi20 = 0;
      r_phi19 = 0;
      r_phi18 = 0;
      if ((*((unsigned long*)(&r_i))) >= 10) {
        r_break_flag0 = 1;
      } else {
        (*((unsigned long*)(&r_j))) = 9;
        int r_break_flag1 = 0;
        while (1 && (!r_break_flag1)) {
          r_phi52 = 1;
          r_phi51 = 0;
          r_phi50 = 0;
          r_phi49 = 0;
          r_phi48 = 0;
          r_phi47 = 0;
          r_phi46 = 0;
          r_phi45 = 0;
          r_phi44 = 0;
          r_phi43 = 0;
          r_phi42 = 0;
          r_phi41 = 0;
          r_phi40 = 0;
          r_phi39 = 0;
          r_phi38 = 0;
          r_phi37 = 0;
          r_phi36 = 0;
          r_phi35 = 0;
          if ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i)))) {
            r_break_flag1 = 1;
          } else {
            r_val7 = (*((unsigned long*)(&r_j)));
            r_val8 = (r_val7 - 1);
            r_phi52 = 0;
            r_phi51 = 0;
            r_phi50 = 0;
            r_phi49 = 0;
            r_phi48 = 0;
            r_phi47 = 0;
            r_phi46 = r_val8;
            r_phi45 = 0;
            r_phi44 = 0;
            r_phi43 = 1;
            r_phi42 = 0;
            r_phi41 = 0;
            r_phi40 = 0;
            r_phi39 = 0;
            r_phi38 = 0;
            r_phi37 = 0;
            r_phi36 = 0;
            r_phi35 = 0;
          }
          if (!r_break_flag1) {
            if (((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 < 1)) {
              r_break_flag1 = 1;
            }
            if (!r_break_flag1) {
              if (((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) {
                r_phi52 = 0;
                r_phi51 = 0;
                r_phi50 = 0;
                r_phi49 = 0;
                r_phi48 = 0;
                r_phi47 = 0;
                r_phi46 = r_val8;
                r_phi45 = 0;
                r_phi44 = 0;
                r_phi43 = 0;
                r_phi42 = 1;
                r_phi41 = 0;
                r_phi40 = 0;
                r_phi39 = 0;
                r_phi38 = 0;
                r_phi37 = 0;
                r_phi36 = 0;
                r_phi35 = 0;
              }
              if ((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (r_val8 >= 10)) {
                r_break_flag1 = 1;
              }
              if (!r_break_flag1) {
                if ((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (r_val8 < 10)) {
                  r_val9 = (*((unsigned long*)(&r_j)));
                  r_phi52 = 0;
                  r_phi51 = 0;
                  r_phi50 = 0;
                  r_phi49 = 0;
                  r_phi48 = 0;
                  r_phi47 = r_val9;
                  r_phi46 = r_val8;
                  r_phi45 = 0;
                  r_phi44 = 0;
                  r_phi43 = 0;
                  r_phi42 = 0;
                  r_phi41 = 1;
                  r_phi40 = 0;
                  r_phi39 = 0;
                  r_phi38 = 0;
                  r_phi37 = 0;
                  r_phi36 = 0;
                  r_phi35 = 0;
                }
                if (((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val9 >= 10)) && (r_val7 >= 1)) && (r_val8 < 10)) {
                  r_break_flag1 = 1;
                }
                if (!r_break_flag1) {
                  if ((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val8 < 10)) && (r_val9 < 10)) {
                    r_val11 = (*((unsigned long*)(&r_j)));
                    r_phi52 = 0;
                    r_phi51 = 0;
                    r_phi50 = 0;
                    r_phi49 = 0;
                    r_phi48 = r_val11;
                    r_phi47 = r_val9;
                    r_phi46 = r_val8;
                    r_phi45 = 0;
                    r_phi44 = 0;
                    r_phi43 = 0;
                    r_phi42 = 0;
                    r_phi41 = 0;
                    r_phi40 = 1;
                    r_phi39 = 0;
                    r_phi38 = 0;
                    r_phi37 = 0;
                    r_phi36 = 0;
                    r_phi35 = 0;
                  }
                  if (((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (r_val11 >= 10)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val8 < 10)) && (r_val9 < 10)) {
                    r_break_flag1 = 1;
                  }
                  if (!r_break_flag1) {
                    if (((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val8 < 10)) && (r_val9 < 10)) {
                      r_val12 = ((float*)r_a)[r_val11];
                      (*((float*)(&r_temp))) = r_val12;
                      r_val13 = (*((unsigned long*)(&r_j)));
                      r_val14 = (r_val13 - 1);
                      r_phi52 = 0;
                      r_phi51 = 0;
                      r_phi50 = 0;
                      r_phi49 = r_val14;
                      r_phi48 = r_val11;
                      r_phi47 = r_val9;
                      r_phi46 = r_val8;
                      r_phi45 = 0;
                      r_phi44 = 0;
                      r_phi43 = 0;
                      r_phi42 = 0;
                      r_phi41 = 0;
                      r_phi40 = 0;
                      r_phi39 = 1;
                      r_phi38 = 0;
                      r_phi37 = 0;
                      r_phi36 = 0;
                      r_phi35 = 0;
                    }
                    if ((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val8 < 10)) && (r_val13 < 1)) && (r_val9 < 10)) {
                      r_break_flag1 = 1;
                    }
                    if (!r_break_flag1) {
                      if ((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val8 < 10)) && (r_val9 < 10)) {
                        r_phi52 = 0;
                        r_phi51 = 0;
                        r_phi50 = 0;
                        r_phi49 = r_val14;
                        r_phi48 = r_val11;
                        r_phi47 = r_val9;
                        r_phi46 = r_val8;
                        r_phi45 = 0;
                        r_phi44 = 0;
                        r_phi43 = 0;
                        r_phi42 = 0;
                        r_phi41 = 0;
                        r_phi40 = 0;
                        r_phi39 = 0;
                        r_phi38 = 1;
                        r_phi37 = 0;
                        r_phi36 = 0;
                        r_phi35 = 0;
                      }
                      if (((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val8 < 10)) && (r_val9 < 10)) && (r_val14 >= 10)) {
                        r_break_flag1 = 1;
                      }
                      if (!r_break_flag1) {
                        if (((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) {
                          r_val15 = (*((unsigned long*)(&r_j)));
                          r_phi52 = 0;
                          r_phi51 = 0;
                          r_phi50 = r_val15;
                          r_phi49 = r_val14;
                          r_phi48 = r_val11;
                          r_phi47 = r_val9;
                          r_phi46 = r_val8;
                          r_phi45 = 0;
                          r_phi44 = 0;
                          r_phi43 = 0;
                          r_phi42 = 0;
                          r_phi41 = 0;
                          r_phi40 = 0;
                          r_phi39 = 0;
                          r_phi38 = 0;
                          r_phi37 = 1;
                          r_phi36 = 0;
                          r_phi35 = 0;
                        }
                        if ((((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val15 >= 10)) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) {
                          r_break_flag1 = 1;
                        }
                        if (!r_break_flag1) {
                          if ((((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val15 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) {
                            ((float*)r_a)[r_val15] = ((float*)r_a)[r_val14];
                            r_val16 = (*((unsigned long*)(&r_j)));
                            r_val17 = (r_val16 - 1);
                            r_phi52 = 0;
                            r_phi51 = r_val17;
                            r_phi50 = r_val15;
                            r_phi49 = r_val14;
                            r_phi48 = r_val11;
                            r_phi47 = r_val9;
                            r_phi46 = r_val8;
                            r_phi45 = 0;
                            r_phi44 = 0;
                            r_phi43 = 0;
                            r_phi42 = 0;
                            r_phi41 = 0;
                            r_phi40 = 0;
                            r_phi39 = 0;
                            r_phi38 = 0;
                            r_phi37 = 0;
                            r_phi36 = 1;
                            r_phi35 = 0;
                          }
                          if (((((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val15 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) && (r_val16 < 1)) {
                            r_break_flag1 = 1;
                          }
                          if (!r_break_flag1) {
                            if (((((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (r_val16 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val15 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) {
                              r_phi52 = 0;
                              r_phi51 = r_val17;
                              r_phi50 = r_val15;
                              r_phi49 = r_val14;
                              r_phi48 = r_val11;
                              r_phi47 = r_val9;
                              r_phi46 = r_val8;
                              r_phi45 = 0;
                              r_phi44 = 0;
                              r_phi43 = 0;
                              r_phi42 = 0;
                              r_phi41 = 0;
                              r_phi40 = 0;
                              r_phi39 = 0;
                              r_phi38 = 0;
                              r_phi37 = 0;
                              r_phi36 = 0;
                              r_phi35 = 1;
                            }
                            if ((((((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (r_val16 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val15 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) && (r_val17 >= 10)) {
                              r_break_flag1 = 1;
                            }
                            if (!r_break_flag1) {
                              if ((((((((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val11 < 10)) && (r_val7 >= 1)) && (r_val13 >= 1)) && (r_val16 >= 1)) && (((float*)r_a)[r_val8] > ((float*)r_a)[r_val9])) && (r_val14 < 10)) && (r_val15 < 10)) && (r_val8 < 10)) && (r_val9 < 10)) && (r_val17 < 10)) {
                                ((float*)r_a)[r_val17] = r_val12;
                              }
                              if ((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (r_val8 < 10)) && (r_val9 < 10)) && ((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10))))) {
                                r_val10 = (*((unsigned long*)(&r_j)));
                                r_phi52 = 0;
                                r_phi51 = 0;
                                r_phi50 = 0;
                                r_phi49 = 0;
                                r_phi48 = 0;
                                r_phi47 = r_val9;
                                r_phi46 = r_val8;
                                r_phi45 = 0;
                                r_phi44 = 0;
                                r_phi43 = 0;
                                r_phi42 = 0;
                                r_phi41 = 0;
                                r_phi40 = 0;
                                r_phi39 = 0;
                                r_phi38 = 0;
                                r_phi37 = 0;
                                r_phi36 = 0;
                                r_phi35 = 0;
                              }
                              if (((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (r_val8 < 10)) && (r_val9 < 10)) && (r_val10 < 1)) && ((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10))))) {
                                r_break_flag1 = 1;
                              }
                              if (!r_break_flag1) {
                                if (((((((*((unsigned long*)(&r_j))) > (*((unsigned long*)(&r_i)))) && (r_val7 >= 1)) && (r_val8 < 10)) && (r_val10 >= 1)) && (r_val9 < 10)) && ((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10))))) {
                                  (*((unsigned long*)(&r_j))) = (r_val10 - 1);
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
      if (!r_break_flag0) {
        if (((*((unsigned long*)(&r_i))) < 10) && ((((((((((((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i)))) || (!(((r_val7 < 1) || (r_val8 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((r_val7 < 1) || (r_val9 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((r_val7 >= 1) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))) {
          r_phi34 = r_phi35;
          r_phi33 = r_phi36;
          r_phi32 = r_phi37;
          r_phi31 = r_phi38;
          r_phi30 = r_phi39;
          r_phi29 = r_phi40;
          r_phi28 = r_phi41;
          r_phi27 = r_phi42;
          r_phi26 = r_phi43;
          r_phi25 = r_phi44;
          r_phi24 = r_phi45;
          r_phi23 = r_phi46;
          r_phi22 = r_phi47;
          r_phi21 = r_phi48;
          r_phi20 = r_phi49;
          r_phi19 = r_phi50;
          r_phi18 = r_phi51;
        }
        if ((((*((unsigned long*)(&r_i))) < 10) && (!r_phi52)) && ((((((((((((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i)))) || (!(((r_val7 < 1) || (r_val8 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((r_val7 < 1) || (r_val9 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((r_val7 >= 1) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))) {
          r_break_flag0 = 1;
        }
        if (!r_break_flag0) {
          if ((((*((unsigned long*)(&r_i))) < 10) && r_phi52) && (((((((((((r_val7 < 1) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (!(((r_val7 < 1) || (r_val9 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((r_val7 < 1) || (r_val8 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))) {
            r_val5 = (*((unsigned long*)(&r_i)));
            r_val6 = (r_val5 + 1);
            r_phi34 = 0;
            r_phi33 = 0;
            r_phi32 = 0;
            r_phi31 = 0;
            r_phi30 = 0;
            r_phi29 = 0;
            r_phi28 = 0;
            r_phi27 = 0;
            r_phi26 = 0;
            r_phi25 = 1;
            r_phi24 = 0;
            r_phi23 = 0;
            r_phi22 = 0;
            r_phi21 = 0;
            r_phi20 = 0;
            r_phi19 = 0;
            r_phi18 = 0;
          }
          if (((((*((unsigned long*)(&r_i))) < 10) && r_phi52) && (r_val6 < r_val5)) && (((((((((((r_val7 < 1) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (!(((r_val7 < 1) || (r_val9 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((r_val7 < 1) || (r_val8 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))) {
            r_break_flag0 = 1;
          }
          if (!r_break_flag0) {
            if (((((*((unsigned long*)(&r_i))) < 10) && (r_val6 >= r_val5)) && r_phi52) && (((((((((((r_val7 < 1) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (!(((r_val7 < 1) || (r_val9 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((r_val7 < 1) || (r_val8 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]))))) {
              (*((unsigned long*)(&r_i))) = r_val6;
            }
          }
        }
      }
    }
  }
  if ((((((((((((!r_phi25) && (!r_phi24)) && (!r_phi29)) && (!r_phi26)) && (!r_phi27)) && (!r_phi34)) && ((((*((unsigned long*)(&r_i))) >= 10) || (!(((!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i)))))))) || ((*((unsigned long*)(&r_i))) >= 10)) || r_phi52))) || (!(((((*((unsigned long*)(&r_i))) >= 10) || (r_val6 >= r_val5)) || (!r_phi52)) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i)))))))))))) && (!r_phi28)) && (!r_phi31)) && (!r_phi33)) && (!r_phi32)) && (!r_phi30)) {
    sassert(0);
  }
  if ((((((((((((!r_phi25) && (!r_phi24)) && (!r_phi29)) && (!r_phi26)) && (!r_phi27)) && ((((*((unsigned long*)(&r_i))) >= 10) || (!(((!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i)))))))) || ((*((unsigned long*)(&r_i))) >= 10)) || r_phi52))) || (!(((((*((unsigned long*)(&r_i))) >= 10) || (r_val6 >= r_val5)) || (!r_phi52)) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i)))))))))))) && (!r_phi28)) && r_phi34) && (!r_phi31)) && (!r_phi33)) && (!r_phi32)) && (!r_phi30)) {
    sassert(0);
  }
  if (((((((((((!r_phi25) && (!r_phi24)) && (!r_phi29)) && r_phi33) && (!r_phi26)) && (!r_phi27)) && (!r_phi28)) && (!r_phi31)) && (!r_phi32)) && (!r_phi30)) && ((((*((unsigned long*)(&r_i))) >= 10) || (!((((*((unsigned long*)(&r_i))) >= 10) || r_phi52) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))))))) || (!(((((*((unsigned long*)(&r_i))) >= 10) || (r_val6 >= r_val5)) || (!r_phi52)) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))))))) {
    sassert(0);
  }
  if ((((((((((!r_phi25) && (!r_phi24)) && (!r_phi29)) && (!r_phi26)) && (!r_phi27)) && (!r_phi28)) && (!r_phi31)) && r_phi32) && (!r_phi30)) && ((((*((unsigned long*)(&r_i))) >= 10) || (!((((*((unsigned long*)(&r_i))) >= 10) || r_phi52) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))))))) || (!(((((*((unsigned long*)(&r_i))) >= 10) || (r_val6 >= r_val5)) || (!r_phi52)) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))))))) {
    sassert(0);
  }
  if (((((((((!r_phi25) && (!r_phi24)) && (!r_phi29)) && (!r_phi26)) && (!r_phi27)) && (!r_phi28)) && r_phi31) && (!r_phi30)) && ((((*((unsigned long*)(&r_i))) >= 10) || (!((((*((unsigned long*)(&r_i))) >= 10) || r_phi52) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))))))) || (!(((((*((unsigned long*)(&r_i))) >= 10) || (r_val6 >= r_val5)) || (!r_phi52)) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))))))) {
    sassert(0);
  }
  if ((((((((!r_phi25) && (!r_phi24)) && (!r_phi29)) && (!r_phi26)) && (!r_phi27)) && (!r_phi28)) && r_phi30) && ((((*((unsigned long*)(&r_i))) >= 10) || (!((((*((unsigned long*)(&r_i))) >= 10) || r_phi52) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))))))) || (!(((((*((unsigned long*)(&r_i))) >= 10) || (r_val6 >= r_val5)) || (!r_phi52)) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))))))) {
    sassert(0);
  }
  if (((((((!r_phi25) && (!r_phi24)) && (!r_phi26)) && (!r_phi27)) && (!r_phi28)) && r_phi29) && ((((*((unsigned long*)(&r_i))) >= 10) || (!((((*((unsigned long*)(&r_i))) >= 10) || r_phi52) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))))))) || (!(((((*((unsigned long*)(&r_i))) >= 10) || (r_val6 >= r_val5)) || (!r_phi52)) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))))))) {
    sassert(0);
  }
  if ((((((!r_phi25) && (!r_phi24)) && (!r_phi26)) && (!r_phi27)) && r_phi28) && ((((*((unsigned long*)(&r_i))) >= 10) || (!(((((*((unsigned long*)(&r_i))) >= 10) || (r_val6 >= r_val5)) || (!r_phi52)) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))))))) || (!((((*((unsigned long*)(&r_i))) >= 10) || r_phi52) || (!(((((((((((r_val7 < 1) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((r_val7 < 1) || (r_val9 < 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!(((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))))))) {
    sassert(0);
  }
  if (((((!r_phi25) && (!r_phi24)) && r_phi27) && (!r_phi26)) && ((((*((unsigned long*)(&r_i))) >= 10) || (!(((((*((unsigned long*)(&r_i))) >= 10) || (r_val6 >= r_val5)) || (!r_phi52)) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))))))) || (!((((*((unsigned long*)(&r_i))) >= 10) || r_phi52) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))))))) {
    sassert(0);
  }
  if ((((!r_phi25) && (!r_phi24)) && r_phi26) && ((((*((unsigned long*)(&r_i))) >= 10) || (!(((((*((unsigned long*)(&r_i))) >= 10) || (r_val6 >= r_val5)) || (!r_phi52)) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))))))) || (!((((*((unsigned long*)(&r_i))) >= 10) || r_phi52) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!(((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))))))) {
    sassert(0);
  }
  if (((!r_phi24) && r_phi25) && ((((*((unsigned long*)(&r_i))) >= 10) || (!(((((*((unsigned long*)(&r_i))) >= 10) || (r_val6 >= r_val5)) || (!r_phi52)) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))))))) || (!((((*((unsigned long*)(&r_i))) >= 10) || r_phi52) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!(((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))))))) {
    sassert(0);
  }
  if (r_phi24 && ((((*((unsigned long*)(&r_i))) >= 10) || (!((((*((unsigned long*)(&r_i))) >= 10) || r_phi52) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))))))) || (!(((((*((unsigned long*)(&r_i))) >= 10) || (r_val6 >= r_val5)) || (!r_phi52)) || (!(((((((((((r_val9 >= 10) || (r_val7 < 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val10 >= 1)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)) || (!((((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9]) || (!(((((((r_val15 >= 10) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (r_val17 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)))))))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val14 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val13 < 1)) || (r_val16 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val17 < 10)) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!((((((((r_val9 >= 10) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val15 < 10)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!((((((((((r_val15 >= 10) || (r_val9 >= 10)) || (r_val7 < 1)) || (r_val11 >= 10)) || (r_val16 >= 1)) || (r_val13 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || (r_val14 >= 10)) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10)))) || (!(((((r_val9 >= 10) || (r_val11 < 10)) || (r_val7 < 1)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))))) || (!(((((((r_val9 >= 10) || (r_val13 >= 1)) || (r_val7 < 1)) || (r_val11 >= 10)) || (((float*)r_a)[r_val8] <= ((float*)r_a)[r_val9])) || ((*((unsigned long*)(&r_j))) <= (*((unsigned long*)(&r_i))))) || (r_val8 >= 10))))))))) {
  }
  int _j = 1;
  while (_j < 10) {
    sassert(((l_a[_j] >= ((float*)r_a)[_j]) || ((((float*)r_a)[_j] - l_a[_j]) < epsilon)) && ((l_a[_j] < ((float*)r_a)[_j]) || ((l_a[_j] - ((float*)r_a)[_j]) < epsilon)));
    _j = (_j + 1);
  }
}