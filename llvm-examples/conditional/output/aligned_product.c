/*@ assigns \nothing; */
int arb_int();
/*@ assigns \nothing;
    ensures cond != 0; */
void assume(int cond);
/*@ requires cond != 0;
    assigns \nothing; */
void sassert(int cond);
void right(int age);

void main() {
  int l_age = arb_int();
  int r_age = arb_int();
  assume(l_age == r_age);
  int l_ret_val = 0;
  char r_age_var0[4];
  char r_ret_val[4];
  (*((unsigned int*)(&r_age_var0))) = r_age;
  (*((unsigned int*)(&r_ret_val))) = 0;
  if ((l_age >= 65) && (((int)r_age) < 65)) {
    l_ret_val = 20;
    if (((int)r_age) <= 12) {
      (*((unsigned int*)(&r_ret_val))) = 50;
    }
  } else {
    if ((l_age >= 65) && (!(((int)r_age) < 65))) {
      l_ret_val = 20;
      (*((unsigned int*)(&r_ret_val))) = 20;
    } else {
      if ((!(l_age >= 65)) && (((int)r_age) < 65)) {
        if ((l_age <= 12) && (((int)r_age) <= 12)) {
          l_ret_val = 50;
          (*((unsigned int*)(&r_ret_val))) = 50;
        } else {
          if ((l_age <= 12) && (!(((int)r_age) <= 12))) {
            l_ret_val = 50;
          } else {
            if ((!(l_age <= 12)) && (((int)r_age) <= 12)) {
              (*((unsigned int*)(&r_ret_val))) = 50;
            } else {
            }
          }
        }
      } else {
        if (l_age <= 12) {
          l_ret_val = 50;
        }
        (*((unsigned int*)(&r_ret_val))) = 20;
      }
    }
  }
  sassert(l_ret_val == (*((unsigned int*)(&r_ret_val))));
}