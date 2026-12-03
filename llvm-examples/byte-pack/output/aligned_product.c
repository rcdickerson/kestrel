/*@ assigns \nothing; */
int arb_int();
/*@ assigns \nothing;
    ensures cond != 0; */
void assume(int cond);
/*@ requires cond != 0;
    assigns \nothing; */
void sassert(int cond);
void right(int n);

void main() {
  int l_n = arb_int();
  int r_n = arb_int();
  assume(l_n == r_n);
  int l_prod = l_n;
  char r_prod[4];
  (*((unsigned int*)(&r_prod))) = r_n;
  sassert(l_prod == (*((unsigned int*)(&r_prod))));
}