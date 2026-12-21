/*
 * Copyright (c) 2026. Released under Apache 2.0.
 * A scratch workspace for proposing a quarter-year step. No acceptance
 * decisions are made here. Integer divisions with a positive divisor floor.
 */
#ifndef SJSU_OFFER_H
#define SJSU_OFFER_H
#include <gmp.h>
enum { POS_MAX = 79, VAR_MAX = 47 };
typedef struct {
    mpz_t solar2, mass[3], bias, keep, base, half, gain[VAR_MAX];
    mpz_t z[12], f[144];
    mpz_t x[6*(POS_MAX+2)], d[12*POS_MAX], s[6*POS_MAX], w[6*POS_MAX];
    mpz_t j[18*VAR_MAX], a[36*VAR_MAX], y[72*(VAR_MAX+2)], rows[6*(VAR_MAX+2)];
    mpz_t t[20], d96[12*VAR_MAX], s96[6*VAR_MAX], w96[6*VAR_MAX];
    mpz_t paired[6*VAR_MAX], diff[VAR_MAX], result[VAR_MAX];
    int p,m;
} Offer;
Offer *offer_new(void);
void offer_free(Offer *v);
int center(Offer *v,int bits);
void jacobian(Offer *v,int bits);
void variation(Offer *v);
int propose(Offer *v,int strict,int retry);
#endif
