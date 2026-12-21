/* Copyright (c) 2026. Released under Apache 2.0.
 * Floating-point tail of a direct second-order Taylor pilot.
 * The two jets store positions and the position rows of the transported frame.
 */
#pragma once
#include "fixed.hpp"
#include <array>

constexpr int D=2, N=3*D, K=2*N, L=D*(D+1)/2;
constexpr int pi1[6]={0,1,2,0,0,1}, pi2[6]={3,3,3,1,2,2};

template<int P, int M>
struct Step {
    using Vec = std::array<double,N>;
    using Row = std::array<double,K>;
    using FrameRows = std::array<Row,N>;
    static_assert(M<=P && P<=80 && M<=48);
    double ratio[3], invacc[P+1], invrad[P+1];
    Vec x[P+3];                 // x[0],x[1] are (q,v)
    FrameRows y[M+3];           // y[0],y[1] make up F
    double ds[6][D][P+1], s[6][P+1], w[6][P+1], recip[6];
    double jac[6][L][M+1], u[6][L][M+1];
    double A[M+1][N][N];

    Step() {
        for (int i=0; i<3; i++) ratio[i]=to_d(narrow(init_ratios[i]));
        for (int n=0; n<=P; n++) {
            invacc[n]=1.0/((n+1)*(n+2));
            invrad[n]=1.0/std::max(1,2*n);
        }
    }

    // Low coefficients through start-1, and all reciprocals, come from Pilot::low.
    void state_part(int start) {
        for (int n=start; n<=P; n++) {
            Vec acc{};
            for (int l=0; l<6; l++) {
                int i=pi1[l], j=pi2[l];
                auto& d=ds[l]; auto& sq=s[l]; auto& wt=w[l];
                double ss=0;
                for (int a=0; a<D; a++) {
                    d[a][n]=j==3 ? x[n][D*i+a] : x[n][D*i+a]-x[n][D*j+a];
                    double o=0;
                    for (int k=0; k<(n+1)/2; k++) o+=d[a][k]*d[a][n-k];
                    ss=ss+o+o;
                    if (n%2==0) ss+=d[a][n/2]*d[a][n/2];
                }
                sq[n]=ss;
                double b=0;
                for (int k=1; k<=n; k++) b+=(sq[k]*wt[n-k])*(2*n+k);
                wt[n]=-((b*invrad[n])*recip[l]);
                for (int a=0; a<D; a++) {
                    double g=0;
                    for (int k=0; k<=n; k++) g+=d[a][k]*wt[n-k];
                    if (j==3) {
                        acc[D*i+a]-=g;
                        double m=ratio[i]*g;
                        for (int p=0; p<3; p++) acc[D*p+a]-=m;
                    } else {
                        acc[D*i+a]-=ratio[j]*g;
                        acc[D*j+a]+=ratio[i]*g;
                    }
                }
            }
            for (int i=0; i<N; i++) x[n+2][i]=acc[i]*invacc[n];
        }
    }

    // Each edge satisfies s J = w (s I - 3 d d^T).
    void jacobians() {
        for (auto& mat : A) for (auto& row : mat) for (auto& value : row) value=0;
        for (int l=0; l<6; l++) {
            int i=pi1[l], j=pi2[l], ix=0;
            auto& d=ds[l]; auto& sq=s[l]; auto& wt=w[l];
            for (int a=0; a<D; a++) for (int b=a; b<D; b++,ix++) {
                auto& z=jac[l][ix]; auto& v=u[l][ix];
                for (int n=0; n<=M; n++) {
                    double g=0;
                    for (int k=0; k<=n; k++) g+=d[a][k]*d[b][n-k];
                    v[n]=(a==b ? sq[n] : 0)-g*3;
                    double h=wt[n]*v[0];
                    for (int k=1; k<=n; k++) h+=wt[n-k]*v[k]-sq[k]*z[n-k];
                    z[n]=h*recip[l];
                    auto add=[&](int a0, int b0) {
                        if (j==3) {
                            A[n][D*i+a0][D*i+b0]-=z[n];
                            double m=ratio[i]*z[n];
                            for (int p=0; p<3; p++) A[n][D*p+a0][D*i+b0]-=m;
                        } else {
                            double t=ratio[j]*z[n], r=ratio[i]*z[n];
                            A[n][D*i+a0][D*i+b0]-=t;
                            A[n][D*i+a0][D*j+b0]+=t;
                            A[n][D*j+a0][D*i+b0]+=r;
                            A[n][D*j+a0][D*j+b0]-=r;
                        }
                    };
                    add(a,b);
                    if (a!=b) add(b,a);
                }
            }
        }
    }

    void transport() {
        for (int n=0; n<=M; n++) {
            for (int i=0; i<N; i++) {
                Row t{};
                for (int k=0; k<=n; k++) for (int j=0; j<N; j++) {
                    double a=A[k][i][j];
                    auto& b=y[n-k][j];
                    for (int c=0; c<K; c++) t[c]+=a*b[c];
                }
                for (int c=0; c<K; c++) y[n+2][i][c]=t[c]*invacc[n];
            }
        }
    }
};
