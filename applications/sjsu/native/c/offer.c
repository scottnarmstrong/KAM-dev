/* Copyright (c) 2026. Released under Apache 2.0.
 * C/GMP proposal with the arithmetic order of SJSUFull.Ten.Proposal and
 * SJSUFull.Giga.Run. Only proposed coefficients and endpoints are returned.
 * No global mutable storage. The same workspace may be reused across steps.
 */
#include "offer.h"
#include <stdlib.h>
#include <string.h>
#define foreach(i,n) for(int i=0;i<(n);++i)
#define eachfield(op) \
    op(z) op(f) op(t) op(x) op(d) op(s) op(w) op(j) op(a) op(y) op(rows) \
    op(d96) op(s96) op(w96) op(paired) op(diff) op(result) op(gain) op(mass)

Offer *offer_new(void) {
    Offer *v=calloc(1,sizeof *v);
    if (!v) return NULL;
    mpz_inits(v->solar2,v->bias,v->keep,v->base,v->half,NULL);
#define start(name) foreach(i,(int)(sizeof v->name / sizeof v->name[0])) mpz_init(v->name[i]);
    eachfield(start)
#undef start
    mpz_set_str(v->solar2,"57697771968001532410172269982053284731643835879416",10);
    mpz_mul(v->solar2,v->solar2,v->solar2);
    mpz_mul_2exp(v->solar2,v->solar2,480);
    mpz_set_str(v->mass[0],"1395421454359699355236462166807131316178308733",10);
    mpz_set_str(v->mass[1],"417750932494184055510557333919189086653117777",10);
    mpz_set_str(v->mass[2],"63812728183446124399693176727058357456362995",10);
    foreach(i,12) {
        mpz_setbit(v->bias,318+320*i);
        mpz_setbit(v->base,112+320*i);
        foreach(h,114) mpz_setbit(v->keep,h+320*i);
    }
    mpz_setbit(v->half,255);
    foreach(i,VAR_MAX) {
        mpz_setbit(v->gain[i],110);
        mpz_fdiv_q_ui(v->gain[i],v->gain[i],(i+1)*(i+2));
    }
    return v;
}

void offer_free(Offer *v) {
    if (!v) return;
    mpz_clears(v->solar2,v->bias,v->keep,v->base,v->half,NULL);
#define stop(name) foreach(i,(int)(sizeof v->name / sizeof v->name[0])) mpz_clear(v->name[i]);
    eachfield(stop)
#undef stop
    free(v);
}

static const int body_i[6]={0,1,2,0,0,1}, body_j[6]={3,3,3,1,2,2};

static int small(mpz_t *x,int a,int b,mpz_srcptr lim) {
    for(int i=a;i<b;++i) if(mpz_cmpabs(x[i],lim)>0) return 0;
    return 1;
}

static int cutoff(Offer *v,int n,int bits) {
    mpz_ptr m=v->t[18];
    int r=160+2*n-bits;
    mpz_set_ui(m,0); mpz_setbit(m,r>0?r:0);
    if(!small(v->d,12*(n-1),12*(n+1),m) || !small(v->w,6*(n-1),6*(n+1),m)) return 0;
    mpz_mul_2exp(m,m,4);
    return small(v->s,6*(n-1),6*(n+1),m);
}

int center(Offer *v,int bits) {
    mpz_t *x=v->x,*d=v->d,*s=v->s,*w=v->w,*acc=v->t;
    mpz_ptr a=v->t[6], b=v->t[7], h=v->t[8];
    foreach(i,12) mpz_set(x[i],v->z[i]);
    foreach(n,POS_MAX) {
        foreach(i,6) mpz_set_ui(acc[i],0);
        foreach(l,6) {
            int i=body_i[l],j=body_j[l], q=6*n+l;
            foreach(r,2) {
                mpz_set(d[2*q+r],x[6*n+2*i+r]);
                if(j!=3) mpz_sub(d[2*q+r],d[2*q+r],x[6*n+2*j+r]);
            }
            mpz_set_ui(a,0);
            foreach(k,(n+1)/2) {
                int u=12*k+2*l,t=12*(n-k)+2*l;
                mpz_addmul(a,d[u],d[t]); mpz_addmul(a,d[u+1],d[t+1]);
            }
            mpz_mul_2exp(a,a,1);
            if(!(n&1)) {
                int u=6*n+2*l;
                mpz_addmul(a,d[u],d[u]); mpz_addmul(a,d[u+1],d[u+1]);
            }
            mpz_fdiv_q_2exp(s[q],a,160);
            if(n==0) {
                if(mpz_sgn(s[l])<=0) return 0;
                mpz_pow_ui(a,s[l],3);
                mpz_fdiv_q(a,v->solar2,a);
                mpz_sqrt(w[l],a);
            } else {
                mpz_set_ui(b,0);
                for(int k=1;k<=n;k++) {
                    mpz_mul_ui(a,s[6*k+l],2*n+k);
                    mpz_submul(b,a,w[6*(n-k)+l]);
                }
                mpz_mul_ui(a,s[l],2*n);
                mpz_fdiv_q(w[q],b,a);
            }
            foreach(r,2) {
                mpz_set_ui(a,0);
                foreach(k,n+1) mpz_addmul(a,d[12*k+2*l+r],w[6*(n-k)+l]);
                mpz_fdiv_q_2exp(a,a,160);
                if(j==3) {
                    mpz_mul_2exp(h,a,160);
                    mpz_sub(acc[2*i+r],acc[2*i+r],h);
                    mpz_mul(h,v->mass[i],a);
                    foreach(p,3) mpz_sub(acc[2*p+r],acc[2*p+r],h);
                } else {
                    mpz_submul(acc[2*i+r],v->mass[j],a);
                    mpz_addmul(acc[2*j+r],v->mass[i],a);
                }
            }
        }
        foreach(i,6) {
            mpz_fdiv_q_2exp(h,acc[i],160);
            mpz_fdiv_q_ui(x[6*(n+2)+i],h,(n+1)*(n+2));
        }
        v->p=n+1;
        if(n>=22 && cutoff(v,n,bits)) break;
    }
    foreach(i,6) {
        mpz_set_ui(a,0); mpz_set_ui(b,0);
        for(int k=v->p+1;k>0;--k) {
            mpz_fdiv_q_2exp(a,a,2); mpz_add(a,a,x[6*k+i]);
            mpz_fdiv_q_2exp(b,b,2); mpz_addmul_ui(b,x[6*k+i],k);
        }
        mpz_fdiv_q_2exp(a,a,2);
        mpz_add(v->z[i],x[i],a); mpz_set(v->z[i+6],b);
    }
    return 1;
}
static void update(Offer *v,mpz_srcptr z,int n,int i,int j,int r,int c) {
    mpz_t *a=v->a+36*n;
    int row=(2*i+r)*6,col=2*i+c,alt=(2*j+r)*6,other=2*j+c;
    mpz_ptr mi=v->t[10],mj=v->t[11];
    mpz_mul(mi,z,v->mass[i]); mpz_fdiv_q_2exp(mi,mi,160);
    if(j==3) {
        mpz_sub(a[row+col],a[row+col],z);
        foreach(k,3) {
            int u=(2*k+r)*6+col;
            mpz_sub(a[u],a[u],mi);
        }
    } else {
        mpz_mul(mj,z,v->mass[j]); mpz_fdiv_q_2exp(mj,mj,160);
        mpz_sub(a[row+col],a[row+col],mj); mpz_add(a[row+other],a[row+other],mj);
        mpz_add(a[alt+col],a[alt+col],mi); mpz_sub(a[alt+other],a[alt+other],mi);
    }
}

static void split_pair(Offer *v,mpz_ptr a,mpz_ptr b,mpz_srcptr t) {
    mpz_add(b,t,v->half); mpz_fdiv_q_2exp(b,b,256);
    mpz_mul_2exp(a,b,256); mpz_sub(a,t,a);
}

void jacobian(Offer *v,int bits) {
    mpz_t *d=v->d96,*s=v->s96,*w=v->w96,*p=v->paired;
    mpz_ptr lo=v->t[0],hi=v->t[1],t=v->t[2];
    int m=VAR_MAX;
    if(bits) for(int n=12;n<VAR_MAX;++n) {
        mpz_set_ui(t,0); mpz_setbit(t,160+2*n-bits);
        if(small(v->w,6*(n-1),6*(n+1),t)) {m=n+1;break;}
    }
    v->m=m=m<v->p?m:v->p;
    foreach(k,12*m) mpz_fdiv_q_2exp(d[k],v->d[k],64);
    foreach(k,6*m) {
        mpz_mul_2exp(p[k],d[2*k+1],256); mpz_add(p[k],p[k],d[2*k]);
        mpz_fdiv_q_2exp(s[k],v->s[k],64); mpz_fdiv_q_2exp(w[k],v->w[k],64);
    }
    foreach(k,36*m) mpz_set_ui(v->a[k],0);
    foreach(l,6) {
        int i=body_i[l],j=body_j[l];
        foreach(n,m) {
            mpz_set_ui(t,0);
            foreach(k,n+1) mpz_addmul(t,d[12*k+2*l],p[6*(n-k)+l]);
            split_pair(v,lo,hi,t);
            mpz_fdiv_q_2exp(lo,lo,96); mpz_fdiv_q_2exp(hi,hi,96);
            mpz_mul_2exp(t,hi,256); mpz_add(t,t,lo);
            mpz_set(v->diff[n],s[6*n+l]); mpz_submul_ui(v->diff[n],t,3);
            mpz_mul(t,w[6*n+l],v->diff[0]);
            for(int k=1;k<=n;k++) {
                mpz_addmul(t,w[6*(n-k)+l],v->diff[k]);
                mpz_submul(t,s[6*k+l],v->result[n-k]);
            }
            split_pair(v,lo,hi,t);
            mpz_ptr u=v->j[3*l*m+n],o=v->j[(3*l+1)*m+n],c=v->j[(3*l+2)*m+n];
            mpz_fdiv_q(u,lo,s[l]); mpz_fdiv_q(o,hi,s[l]);
            mpz_add(c,w[6*n+l],u); mpz_neg(c,c);
            mpz_mul_2exp(v->result[n],o,256); mpz_add(v->result[n],v->result[n],u);
            update(v,u,n,i,j,0,0); update(v,o,n,i,j,0,1);
            update(v,o,n,i,j,1,0); update(v,c,n,i,j,1,1);
        }
    }
}

static void split_row(Offer *v,mpz_t *dest,mpz_srcptr z,int shift) {
    mpz_ptr a=v->t[3],x=v->t[4];
    mpz_mul_2exp(a,v->base,shift); mpz_add(a,a,z);
    if(mpz_sgn(a)<0) mpz_set_ui(a,0);
    mpz_fdiv_q_2exp(a,a,shift);
    mpz_set_ui(x,0); mpz_setbit(x,112);
    foreach(k,12) {
        mpz_fdiv_r_2exp(dest[k],a,114); mpz_sub(dest[k],dest[k],x);
        mpz_fdiv_q_2exp(a,a,320);
    }
}

void variation(Offer *v) {
    mpz_ptr t=v->t[0],x=v->t[1],y=v->t[2];
    int m=v->m;
    foreach(i,12) {
        mpz_ptr row=v->rows[i];
        mpz_set_ui(row,0);
        for(int k=11;k>=0;k--) {
            mpz_mul_2exp(row,row,320);
            mpz_add(row,row,v->f[12*i+k]); mpz_set(v->y[12*i+k],v->f[12*i+k]);
        }
    }
    foreach(n,m) foreach(i,6) {
        mpz_set_ui(t,0);
        foreach(k,n+1) foreach(r,6)
            mpz_addmul(t,v->a[36*k+6*i+r],v->rows[6*(n-k)+r]);
        mpz_ptr z=v->rows[6*(n+2)+i];
        mpz_mul(t,t,v->gain[n]); mpz_add(t,t,v->bias);
        if(mpz_sgn(t)<0) mpz_set_ui(t,0);
        mpz_fdiv_q_2exp(t,t,206); mpz_and(t,t,v->keep); mpz_sub(z,t,v->base);
        split_row(v,v->y+72*(n+2)+12*i,z,0);
    }
    foreach(i,6) {
        mpz_set(x,v->rows[i]); mpz_set_ui(y,0);
        for(int k=1;k<m+2;k++) {
            mpz_mul_2exp(x,x,2); mpz_add(x,x,v->rows[6*k+i]);
            mpz_mul_2exp(y,y,2); mpz_addmul_ui(y,v->rows[6*k+i],k);
        }
        split_row(v,v->f+12*i,x,2*m+2); split_row(v,v->f+12*i+72,y,2*m);
    }
}

int propose(Offer *v,int strict,int retry) {
    if(!center(v,retry?1000:(strict?171:155))) return 0;
    jacobian(v,retry?0:(strict?93:83)); variation(v);
    return 1;
}
