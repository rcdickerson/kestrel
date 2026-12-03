void right(void *a, void *b);
void llvm_memset_p0_i64(void *arg0, char arg1, unsigned long arg2, unsigned char arg3);
void _RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(unsigned long arg0, unsigned long arg1, void *arg2);
void _RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_add_overflow(void *arg0);
char alloc_5d2ee394d6cfc9bc3d9d880d91fe8220[38] = "llvm-examples/loop-alignment/right.rs\000";
struct literal_struct_0 {
    void *field0;
    char field1[16];
};
struct literal_struct_0 alloc_0b8d4325adacc96c98125829e397f6bf = {"llvm-examples/loop-alignment/right.rs", "%\000\000\000\000\000\000\000\t\000\000\000\020\000\000\000"};
struct literal_struct_0 alloc_e08b8f2b0a3e293c3668d56d940f8468 = {"llvm-examples/loop-alignment/right.rs", "%\000\000\000\000\000\000\000\t\000\000\000\t\000\000\000"};
struct literal_struct_0 alloc_cc41d17d5a9f127d988c0a9be0945e9f = {"llvm-examples/loop-alignment/right.rs", "%\000\000\000\000\000\000\000\n\000\000\000\024\000\000\000"};
struct literal_struct_0 alloc_542c985c08087436c995ec63d22547ce = {"llvm-examples/loop-alignment/right.rs", "%\000\000\000\000\000\000\000\n\000\000\000\v\000\000\000"};
struct literal_struct_0 alloc_2a88a997bb9f1e7a11884c35234a2edc = {"llvm-examples/loop-alignment/right.rs", "%\000\000\000\000\000\000\000\n\000\000\000\t\000\000\000"};
struct literal_struct_0 alloc_7ca5d214dc51ac013b8e907289789fb4 = {"llvm-examples/loop-alignment/right.rs", "%\000\000\000\000\000\000\000\v\000\000\000\r\000\000\000"};
void right(void *a, void *b) {
    char n[8];
    char b_var1[8];
    char a_var2[8];
    char d[84];
    char j[8];
    unsigned long val5;
    unsigned long val6;
    unsigned long val7;
    unsigned long val8;
    unsigned long val9;
    unsigned long val10;
    unsigned long val11;
    unsigned long phi12;
    unsigned long phi13;
    unsigned long phi14;
    unsigned long phi15;
    unsigned char phi16;
    unsigned char phi17;
    unsigned char phi18;
    unsigned char phi19;
    unsigned char phi20;
    unsigned char phi21;
    *(void **)(&a_var2) = a;
    *(void **)(&b_var1) = b;
    *(unsigned long *)(&n) = 20UL;
    *(unsigned long *)(&j) = 1UL;
    llvm_memset_p0_i64(&d, 0U, 84UL, 0U);
    ((unsigned int *)(&d))[1UL] = *((unsigned int *)b);
    while (1U)
        {
            phi21 = 0U;
            phi20 = 0U;
            phi19 = 0U;
            phi18 = 0U;
            phi17 = 0U;
            phi16 = 1U;
            phi15 = 0UL;
            phi14 = 0UL;
            phi13 = 0UL;
            phi12 = 0UL;
            if (*(unsigned long *)(&j) > 19UL) {
                break;
            } else {
                val5 = *(unsigned long *)(&j);
                phi21 = 0U;
                phi20 = 0U;
                phi19 = 0U;
                phi18 = 0U;
                phi17 = 1U;
                phi16 = 0U;
                phi15 = val5;
                phi14 = 0UL;
                phi13 = 0UL;
                phi12 = 0UL;
            }
            if (*(unsigned long *)(&j) <= 19UL && val5 >= 21UL) {
                break;
            }
            if (*(unsigned long *)(&j) <= 19UL && val5 < 21UL) {
                val6 = *(unsigned long *)(&j);
                phi21 = 0U;
                phi20 = 0U;
                phi19 = 0U;
                phi18 = 1U;
                phi17 = 0U;
                phi16 = 0U;
                phi15 = val5;
                phi14 = val6;
                phi13 = 0UL;
                phi12 = 0UL;
            }
            if (*(unsigned long *)(&j) <= 19UL && val5 < 21UL && val6 >= 21UL) {
                break;
            }
            if (*(unsigned long *)(&j) <= 19UL && val5 < 21UL && val6 < 21UL) {
                ((unsigned int *)b)[val6] = ((unsigned int *)a)[val5];
                val7 = *(unsigned long *)(&j);
                phi21 = 0U;
                phi20 = 0U;
                phi19 = 1U;
                phi18 = 0U;
                phi17 = 0U;
                phi16 = 0U;
                phi15 = val5;
                phi14 = val6;
                phi13 = val7;
                phi12 = 0UL;
            }
            if (*(unsigned long *)(&j) <= 19UL && val5 < 21UL && val6 < 21UL && val7 >= 21UL) {
                break;
            }
            if (*(unsigned long *)(&j) <= 19UL && val5 < 21UL && val7 < 21UL && val6 < 21UL) {
                val8 = *(unsigned long *)(&j);
                val9 = val8 + 1UL;
                phi21 = 0U;
                phi20 = 1U;
                phi19 = 0U;
                phi18 = 0U;
                phi17 = 0U;
                phi16 = 0U;
                phi15 = val5;
                phi14 = val6;
                phi13 = val7;
                phi12 = val9;
            }
            if (*(unsigned long *)(&j) <= 19UL && val5 < 21UL && val7 < 21UL && val9 < val8 && val6 < 21UL) {
                break;
            }
            if (*(unsigned long *)(&j) <= 19UL && val5 < 21UL && val7 < 21UL && val9 >= val8 && val6 < 21UL) {
                phi21 = 1U;
                phi20 = 0U;
                phi19 = 0U;
                phi18 = 0U;
                phi17 = 0U;
                phi16 = 0U;
                phi15 = val5;
                phi14 = val6;
                phi13 = val7;
                phi12 = val9;
            }
            if (*(unsigned long *)(&j) <= 19UL && val5 < 21UL && val7 < 21UL && val9 >= val8 && val6 < 21UL && val9 >= 21UL) {
                break;
            }
            if (*(unsigned long *)(&j) <= 19UL && val5 < 21UL && val7 < 21UL && val9 >= val8 && val6 < 21UL && val9 < 21UL) {
                ((unsigned int *)(&d))[val9] = ((unsigned int *)b)[val7];
                val10 = *(unsigned long *)(&j);
                val11 = val10 + 1UL;
                phi21 = 0U;
                phi20 = 0U;
                phi19 = 0U;
                phi18 = 0U;
                phi17 = 0U;
                phi16 = 0U;
                phi15 = val5;
                phi14 = val6;
                phi13 = val7;
                phi12 = val9;
            }
            if (*(unsigned long *)(&j) <= 19UL && val5 < 21UL && val7 < 21UL && val9 >= val8 && val6 < 21UL && val9 < 21UL && val11 < val10) {
                break;
            }
            if (*(unsigned long *)(&j) <= 19UL && val5 < 21UL && val7 < 21UL && val11 >= val10 && val9 >= val8 && val6 < 21UL && val9 < 21UL) {
                *(unsigned long *)(&j) = val11;
            }
        }
    if ((*(unsigned long *)(&j) > 19UL || val9 < val8 || val11 < val10 || val6 >= 21UL || val7 >= 21UL || val5 >= 21UL || val9 >= 21UL) && !phi16 && !phi17 && !phi19 && !phi20 && !phi21 && !phi18) {
        _RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_add_overflow(&alloc_7ca5d214dc51ac013b8e907289789fb4);
    }
    if ((*(unsigned long *)(&j) > 19UL || val9 < val8 || val11 < val10 || val6 >= 21UL || val7 >= 21UL || val5 >= 21UL || val9 >= 21UL) && !phi16 && !phi17 && !phi19 && !phi20 && !phi18 && phi21) {
        _RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(phi12, 21UL, &alloc_2a88a997bb9f1e7a11884c35234a2edc);
    }
    if ((*(unsigned long *)(&j) > 19UL || val9 < val8 || val11 < val10 || val6 >= 21UL || val7 >= 21UL || val5 >= 21UL || val9 >= 21UL) && !phi16 && !phi17 && !phi19 && phi20 && !phi18) {
        _RNvNtNtCscI6d9CVNmLh_4core9panicking11panic_const24panic_const_add_overflow(&alloc_542c985c08087436c995ec63d22547ce);
    }
    if ((*(unsigned long *)(&j) > 19UL || val9 < val8 || val11 < val10 || val6 >= 21UL || val7 >= 21UL || val5 >= 21UL || val9 >= 21UL) && !phi16 && !phi17 && phi19 && !phi18) {
        _RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(phi13, 21UL, &alloc_cc41d17d5a9f127d988c0a9be0945e9f);
    }
    if ((*(unsigned long *)(&j) > 19UL || val9 < val8 || val6 >= 21UL || val5 >= 21UL || !(*(unsigned long *)(&j) > 19UL || val11 >= val10 || val9 < val8 || val6 >= 21UL || val7 >= 21UL || val5 >= 21UL || val9 >= 21UL) || !(*(unsigned long *)(&j) > 19UL || val7 < 21UL || val6 >= 21UL) || !(*(unsigned long *)(&j) > 19UL || val9 < val8 || val9 < 21UL || val6 >= 21UL || val7 >= 21UL || val5 >= 21UL)) && !phi16 && !phi17 && phi18) {
        _RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(phi14, 21UL, &alloc_e08b8f2b0a3e293c3668d56d940f8468);
    }
    if (!phi16 && phi17 && (*(unsigned long *)(&j) > 19UL || val6 >= 21UL || val7 >= 21UL || val5 >= 21UL || !(*(unsigned long *)(&j) > 19UL || val11 >= val10 || val9 < val8 || val6 >= 21UL || val7 >= 21UL || val5 >= 21UL || val9 >= 21UL) || !(*(unsigned long *)(&j) > 19UL || val9 < val8 || val9 < 21UL || val6 >= 21UL || val7 >= 21UL) || !(*(unsigned long *)(&j) > 19UL || val9 >= val8 || val6 >= 21UL || val7 >= 21UL))) {
        _RNvNtCscI6d9CVNmLh_4core9panicking18panic_bounds_check(phi15, 21UL, &alloc_0b8d4325adacc96c98125829e397f6bf);
    }
    if ((*(unsigned long *)(&j) > 19UL || val6 >= 21UL || val5 >= 21UL || !(*(unsigned long *)(&j) > 19UL || val11 >= val10 || val9 < val8 || val6 >= 21UL || val7 >= 21UL || val5 >= 21UL || val9 >= 21UL) || !(*(unsigned long *)(&j) > 19UL || val7 < 21UL || val6 >= 21UL) || !(*(unsigned long *)(&j) > 19UL || val9 < val8 || val9 < 21UL || val6 >= 21UL || val7 >= 21UL || val5 >= 21UL) || !(*(unsigned long *)(&j) > 19UL || val9 >= val8 || val6 >= 21UL || val7 >= 21UL)) && phi16) {
        ((unsigned int *)b)[20UL] = ((unsigned int *)a)[20UL];
        return;
    }
}
