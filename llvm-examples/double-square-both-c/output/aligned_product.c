/*@ assigns \nothing; */
int arb_int();
/*@ assigns \nothing;
    ensures cond != 0; */
void assume(int cond);
/*@ requires cond != 0;
    assigns \nothing; */
void sassert(int cond);
void main() {
  int l_x = arb_int();
  int r_x = arb_int();
  assume(l_x == r_x);
  int l_z = 0;
  int l_y = 0;
  l_z = (2 * l_x);
  int r_z = 0;
  int r_y = 0;
  r_z = (2 * r_x);
  while ((l_z > 0) && (r_z > 0)) {
    l_z = (l_z - 1);
    l_y = (l_y + l_x);
    r_z = (r_z - 1);
    r_y = (r_y + r_x);
  }
  if (l_z > 0) {
    while (l_z > 0) {
      assume(!(r_z > 0));
      l_z = (l_z - 1);
      l_y = (l_y + l_x);
    }
  }
  if (r_z > 0) {
    while (r_z > 0) {
      assume(!(l_z > 0));
      r_z = (r_z - 1);
      r_y = (r_y + r_x);
    }
  }
  sassert(l_y == r_y);
}