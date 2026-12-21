/* Copyright (c) 2026. Released under Apache 2.0.
 * A proposed endpoint only. No orbital test or acceptance decision is made here.
 * Input and output have the worker's velocity sign in either time direction.
 */
#include <stdio.h>
#include "../c/offer.h"
#include <errno.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    char *end;
    errno = 0;
    long steps = strtol(argv[1], &end, 10);
    if (errno || *end || steps < 1 || steps > 10000) return 2;
    if ((strcmp(argv[2], "0") && strcmp(argv[2], "1")) ||
        (strcmp(argv[3], "0") && strcmp(argv[3], "1"))) return 2;
    Offer *v = offer_new();
    if (!v) return 3;
    int status = 0;
    for (int i = 0; i < 156; ++i) {
        if (!mpz_inp_str(i < 12 ? v->z[i] : v->f[i-12], stdin, 10)) {
            status = 4;
            goto cleanup;
        }
    }
    for (long i = 0; i < steps; ++i) {
        if (!propose(v, argv[2][0]-'0', argv[3][0]-'0')) {
            status = 5;
            goto cleanup;
        }
    }
    for (int i = 0; i < 156; ++i) {
        if (i) putchar(' ');
        mpz_out_str(stdout, 10, i < 12 ? v->z[i] : v->f[i-12]);
    }
    putchar('\n');
    if (fflush(stdout) || ferror(stdout)) status = 6;
cleanup:
    offer_free(v);
    return status;
}
