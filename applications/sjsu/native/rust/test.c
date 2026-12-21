/* Copyright (c) 2026. Released under Apache 2.0.
 * A differential test of the fast path and its handoff to GMP.
 */
#include <stdio.h>
#include "bridge.c"

static void fill(Offer *v, gmp_randstate_t g, int m) {
    v->m = m;
    for (int j = 0; j < m*36; ++j) {
        mpz_urandomb(v->a[j], g, 88);
        if (j % 7 < 4) mpz_neg(v->a[j], v->a[j]);
    }
    for (int j = 0; j < 144; ++j) {
        mpz_urandomb(v->f[j], g, 98);
        if (j % 3 == 0) mpz_neg(v->f[j], v->f[j]);
    }
}

static int trial(Offer *v, Offer *reference, int expected) {
    reference->m = v->m;
    for (int i = 0; i < v->m*36; ++i) mpz_set(reference->a[i], v->a[i]);
    for (int i = 0; i < 144; ++i) mpz_set(reference->f[i], v->f[i]);
    for (int i = 0; i < (v->m+2)*72; ++i) mpz_set_si(v->y[i], -31);
    int ok = try_variation(v);
    if (ok != expected) return 0;
    if (!ok) {
        for (int i = 0; i < 144; ++i)
            if (mpz_cmp(v->f[i], reference->f[i])) return 0;
        for (int i = 0; i < (v->m+2)*72; ++i)
            if (mpz_cmp_si(v->y[i], -31)) return 0;
        variation(v);
    }
    variation(reference);
    for (int i = 0; i < 144; ++i)
        if (mpz_cmp(v->f[i], reference->f[i])) return 0;
    for (int i = 0; i < (v->m+2)*72; ++i)
        if (mpz_cmp(v->y[i], reference->y[i])) return 0;
    return 1;
}

int main(void) {
    gmp_randstate_t g;
    gmp_randinit_default(g);
    gmp_randseed_ui(g, 318);
    Offer *v = offer_new(), *ref = offer_new();
    if (!v || !ref) return 1;
    for (int m = 1; m <= VAR_MAX; ++m) {
        fill(v, g, m);
        if (!trial(v, ref, 1)) {
            fprintf(stderr, "mismatch at degree %d\n", m);
            return 2;
        }
    }
    for (int sign = -1; sign <= 1; sign += 2) {
        for (int k = 0; k < 4; ++k) {
            v->m = 2;
            for (int i = 0; i < v->m*36; ++i) mpz_set_ui(v->a[i], 0);
            for (int i = 0; i < 144; ++i) mpz_set_ui(v->f[i], 0);
            mpz_setbit(v->f[0], 100);
            if (k != 1) mpz_sub_ui(v->f[0], v->f[0], 1);
            if (sign < 0) mpz_neg(v->f[0], v->f[0]);
            if (k == 2) mpz_setbit(v->a[36], 100);
            if (k == 3) mpz_setbit(v->a[36], 99);
            /* k=0 fits, k=1,2 reject an input, k=3 rejects a later product. */
            if (!trial(v, ref, k == 0)) return 3 + k;
        }
    }
    gmp_randclear(g);
    offer_free(v);
    offer_free(ref);
    puts("PASS all 47 degrees, signed coefficient limits, rejection and fallback");
    return 0;
}
