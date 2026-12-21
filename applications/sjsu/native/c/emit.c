/* Copyright (c) 2026. Released under Apache 2.0.
 * Move proposed coefficients through a file, never into Lean's runtime.
 * Input: one line, 12 + 144 signed decimal integers, optionally "/...".
 * Output: fixed-width little-endian 6-bit groups plus ASCII 33.
 */
#include <stdio.h>
#include "offer.h"
#include <stdlib.h>
#include <errno.h>

static int words(Offer *v,mpz_t *x,int count,int digits) {
    mpz_ptr t=v->t[15],bias=v->t[16];
    mpz_set_ui(bias,0); mpz_setbit(bias,6*digits-1);
    for(int i=0;i<count;++i) {
        mpz_add(t,bias,x[i]);
        if(mpz_sgn(t)<0 || mpz_sizeinbase(t,2)>(size_t)(digits*6)) return 0;
        unsigned char bytes[30]={0};
        size_t used=0;
        mpz_export(bytes,&used,-1,1,0,2,t);
        for(int j=0;j<digits;++j) bytes[j]+=33;
        if(fwrite(bytes,1,digits,stdout)!=(size_t)digits) return 0;
    }
    return 1;
}

static int record(Offer *v) {
    if(putchar(33+v->p)==EOF || putchar(33+v->m)==EOF) return 0;
    return words(v,v->x,6*(v->p+2),30) && words(v,v->s,6*v->p,30) &&
      words(v,v->w,6*v->p,30) && words(v,v->z,12,30) &&
      words(v,v->j,18*v->m,20) && words(v,v->y,72*(v->m+2),20) &&
      words(v,v->f,144,20);
}

static int number(const char *arg,int low,int high) {
    char *end;
    errno=0;
    long q=strtol(arg,&end,10);
    if(errno || end==arg || *end || q<low || q>high) return -1;
    return (int)q;
}

int main(int argc,char **argv) {
    if(argc!=4) return 2;
    int count=number(argv[1],1,10000),mode=number(argv[2],0,1),retry=number(argv[3],0,1);
    if(count<1 || mode<0 || retry<0) return 2;
    Offer *v=offer_new();
    if(!v) return 3;
    int rc=0;
    for(int i=0;i<156;++i) {
        if(!mpz_inp_str(i<12?v->z[i]:v->f[i-12],stdin,10)) {rc=4;goto finish;}
    }
    for(int i=0;i<count;i++) {
        if(!propose(v,mode,retry) || !record(v)) {rc=5;goto finish;}
    }
    for(int i=0;i<156;++i) {
        if(i) fputc(' ',stderr);
        mpz_out_str(stderr,10,i<12?v->z[i]:v->f[i-12]);
    }
    fputc('\n',stderr);
finish:
    offer_free(v);
    if(fflush(stdout) || ferror(stdout) || ferror(stdin)) return 6;
    return rc;
}
