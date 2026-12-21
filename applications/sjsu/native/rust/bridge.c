/* Copyright (c) 2026. Released under Apache 2.0.
 * A proposed variation step. If any scalar does not fit, the original
 * GMP recurrence runs from its unmodified inputs. No proof decisions.
 */
#include "../c/offer.h"
#include <stddef.h>

typedef __int128 I;
typedef unsigned __int128 U;
_Static_assert(VAR_MAX == 47 && sizeof(I) == 16, "variation.rs array layout");

extern int rust_variation(size_t m, const I *jac, I *f, I *y);

static int load(I *p, mpz_t *x, int n) {
    for (int i = 0; i < n; ++i) {
        if (mpz_sizeinbase(x[i], 2) > 100) return 0;
        U w = 0;
        mpz_export(&w, NULL, 1, sizeof(w), 0, 0, x[i]);
        p[i] = mpz_sgn(x[i]) < 0 ? -(I)w : (I)w;
    }
    return 1;
}

static void store(mpz_t *p, const I *x, int n) {
    for (int i = 0; i < n; ++i) {
        U w = x[i] < 0 ? 0 - (U)x[i] : (U)x[i];
        mpz_import(p[i], 1, 1, sizeof(w), 0, 0, &w);
        if (x[i] < 0) mpz_neg(p[i], p[i]);
    }
}

/* Rust receives disjoint, aligned, initialized arrays of fixed sizes.
 * No update to the GMP workspace is visible until the step succeeds. */
static int try_variation(Offer *v) {
    _Alignas(16) I a[36*VAR_MAX] = {0}, f[144] = {0}, y[72*(VAR_MAX+2)] = {0};
    if (v->m < 1 || v->m > VAR_MAX) return 0;
    if (!load(a, v->a, 36*v->m) || !load(f, v->f, 144)) return 0;
    if (!rust_variation((size_t)v->m, a, f, y)) return 0;
    store(v->y, y, 72*(v->m+2));
    store(v->f, f, 144);
    return 1;
}

int rust_propose(Offer *v, int strict, int retry) {
    if (!center(v, retry ? 1000 : (strict ? 171 : 155))) return 0;
    jacobian(v, retry ? 0 : (strict ? 93 : 83));
    if (!try_variation(v)) variation(v);
    return 1;
}
