/* Copyright (c) 2026. Released under Apache 2.0.
 * A candidate for the higher-precision ten-billion-year tests.
 * No generated number is trusted by Lean.
 */
#include "../c/offer.h"

#ifdef USE_RUST
extern int rust_propose(Offer *, int, int);
#define base_proposal rust_propose
#else
#define base_proposal propose
#endif

/* v->x has stored position coefficients including the two integrated terms.
 * The current degrees can change at every step. Explicitly zero the tail. */
int refined_propose(Offer *v, int strict, int retry) {
    if (!strict || !base_proposal(v, 1, retry)) return 0;
    for (int i = 6*(v->p+2); i < 6*(POS_MAX+2); ++i) mpz_set_ui(v->x[i], 0);
    static const int origin[6] = {0, 1, 2, 0, 0, 1};
    static const int other[6] = {3, 3, 3, 1, 2, 2};
    mpz_ptr tmp = v->t[0], rem = v->t[1];
    for (int e = 0; e < 6; ++e) {
        for (int n = 0; n < POS_MAX; ++n) {
            for (int j = 0; j < 2; ++j) {
                mpz_ptr d = v->d[12*n+2*e+j];
                mpz_set(d, v->x[6*n+2*origin[e]+j]);
                if (other[e] != 3) mpz_sub(d, d, v->x[6*n+2*other[e]+j]);
            }
            mpz_ptr s = v->s[6*n+e], w = v->w[6*n+e];
            mpz_set_ui(s, 0);
            for (int k = 0; k < (n+1)/2; ++k) {
                int a = 12*k+2*e, b = 12*(n-k)+2*e;
                mpz_addmul(s, v->d[a], v->d[b]);
                mpz_addmul(s, v->d[a+1], v->d[b+1]);
            }
            mpz_mul_2exp(s, s, 1);
            if (!(n&1)) {
                int a = 6*n+2*e;
                mpz_addmul(s, v->d[a], v->d[a]);
                mpz_addmul(s, v->d[a+1], v->d[a+1]);
            }
            if (!n) {
                if (mpz_sgn(s) <= 0) return 0;
                mpz_pow_ui(tmp, s, 3);
                /* solar2 already includes 480 zeros. The new numerator has 1024. */
                mpz_mul_2exp(rem, v->solar2, 544);
                mpz_fdiv_q(tmp, rem, tmp);
                mpz_sqrt(w, tmp);
            } else {
                mpz_set_ui(rem, 0);
                for (int k = 1; k <= n; ++k) {
                    mpz_mul_ui(tmp, v->s[6*k+e], 2*n+k);
                    mpz_submul(rem, tmp, v->w[6*(n-k)+e]);
                }
                mpz_mul_ui(tmp, v->s[e], 2*n);
                mpz_fdiv_q(w, rem, tmp);
            }
        }
        /* The decoder shifts the first field by 160 bits, including the sign. */
        for (int n = 0; n < POS_MAX; ++n) {
            int k = 6*n+e;
            mpz_fdiv_q_2exp(v->s[k], v->w[k], 160);
            mpz_fdiv_r_2exp(v->w[k], v->w[k], 160);
        }
    }
    v->p = POS_MAX;
    return 1;
}
