// Symplectic tangent-flow pilot for the Sun-Jupiter-Saturn-Uranus problem.
//
// Floating-point (binary64) experiment, not a validated computation. It follows one orbit of the
// four-body problem in canonical heliocentric variables together with the exact derivative of the
// numerical map, and records how large a transported frame F(t) and its inverse become.
//
// Variables. q_i is the position of planet i relative to the Sun; w_i = p_i / beta_i is the
// "Kepler velocity", where p_i = m_i b_i is the barycentric momentum and
// beta_i = m_0 m_i / (m_0 + m_i). With c_i = m_i / m_0, kappa = G m_0 and
// sigma_i = c_i / (1 + c_i):
//
//   H / (unit)  =  sum_i beta_i ( |w_i|^2 / 2 - kappa (1 + c_i) / |q_i| )              (A, Kepler)
//               +  sum_{i<j} beta_i beta_j w_i.w_j / kappa                             (T1)
//               -  sum_{i<j} kappa^2 c_i c_j / |q_i - q_j|                             (U1)
//
// The physical Sun-relative velocity is v_i = w_i / (1 + c_i) + sum_j sigma_j w_j.
//
// Integrator. A symmetric splitting for H = A + B with B = T1 + U1: SABA_n of Laskar and Robutel
// (2001) or ABA(8,6,4) of Blanes et al. (2013). The flow of B over tau is replaced by
// T1(tau/2) U1(tau) T1(tau/2). Every factor is an exact flow, so the
// map is symplectic and time-reversible, and its derivative (computed here factor by factor) is
// symplectic for the form Omega = sum_i beta_i dq_i ^ dw_i up to rounding.
//
// Frames. The caller supplies F(0) and W(0) = Omega^{-T} F(0)^{-T} in (q, w) coordinates. Then
// G(t) = W(t)^T Omega is the inverse of F(t), obtained without inverting anything. Norms are
// taken in physical (q, v) coordinates: maximum absolute row sum.
//
// Build:  clang++ -O3 -mcpu=native -std=c++17 -DDIM=2 -o sjsu_tangent2 sjsu_tangent.cpp
// Usage:  sjsu_tangent2 <input file> <output prefix>

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#ifndef DIM
#define DIM 2
#endif

static const int D = DIM;
static const int NP = 3;
static const int HALF = D * NP;      // number of position coordinates
static const int K = 2 * HALF;       // state dimension
static const int NS = 2 * D;         // size of one planet's Kepler block
static const int MAXC = 2 * K;

// ------------------------------------------------------------------ dual numbers (NS partials)
struct Du {
  double v;
  double d[NS];
};
static inline Du cst(double a) { Du r; r.v = a; for (int k = 0; k < NS; k++) r.d[k] = 0; return r; }
static inline Du operator+(const Du& a, const Du& b) { Du r; r.v = a.v + b.v; for (int k = 0; k < NS; k++) r.d[k] = a.d[k] + b.d[k]; return r; }
static inline Du operator-(const Du& a, const Du& b) { Du r; r.v = a.v - b.v; for (int k = 0; k < NS; k++) r.d[k] = a.d[k] - b.d[k]; return r; }
static inline Du operator-(const Du& a) { Du r; r.v = -a.v; for (int k = 0; k < NS; k++) r.d[k] = -a.d[k]; return r; }
static inline Du operator*(const Du& a, const Du& b) { Du r; r.v = a.v * b.v; for (int k = 0; k < NS; k++) r.d[k] = a.d[k] * b.v + a.v * b.d[k]; return r; }
static inline Du operator*(double a, const Du& b) { Du r; r.v = a * b.v; for (int k = 0; k < NS; k++) r.d[k] = a * b.d[k]; return r; }
static inline Du operator*(const Du& b, double a) { return a * b; }
static inline Du operator+(const Du& b, double a) { Du r = b; r.v += a; return r; }
static inline Du operator+(double a, const Du& b) { Du r = b; r.v += a; return r; }
static inline Du operator-(double a, const Du& b) { Du r; r.v = a - b.v; for (int k = 0; k < NS; k++) r.d[k] = -b.d[k]; return r; }
static inline Du operator/(const Du& a, const Du& b) {
  Du r; double ib = 1.0 / b.v; r.v = a.v * ib;
  for (int k = 0; k < NS; k++) r.d[k] = (a.d[k] - r.v * b.d[k]) * ib;
  return r;
}
static inline Du operator/(double a, const Du& b) { return cst(a) / b; }
static inline Du dsqrt(const Du& a) { Du r; r.v = std::sqrt(a.v); double h = 0.5 / r.v; for (int k = 0; k < NS; k++) r.d[k] = a.d[k] * h; return r; }

// ------------------------------------------------------------------ system and state
struct System {
  double kappa;
  double c[NP], mu[NP], sigma[NP], beta[NP];
  double L[NP][NP], Linv[NP][NP];   // v = L w (per Cartesian component)
};
static System S;
static double q[NP][D], w[NP][D];
static double T[K][MAXC];           // tangent columns, rows: q block then w block
static int ncol = 0;
static long kepler_iters = 0, kepler_calls = 0, kepler_fail = 0;

static void setup_system(double kappa, const double* c) {
  S.kappa = kappa;
  for (int i = 0; i < NP; i++) {
    S.c[i] = c[i];
    S.mu[i] = kappa * (1.0 + c[i]);
    S.sigma[i] = c[i] / (1.0 + c[i]);
    S.beta[i] = kappa * S.sigma[i];
  }
  for (int i = 0; i < NP; i++)
    for (int j = 0; j < NP; j++) S.L[i][j] = (i == j ? 1.0 / (1.0 + c[i]) : 0.0) + S.sigma[j];
  // 3x3 inverse by cofactors
  double (*a)[NP] = S.L;
  double det = a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0]) +
               a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]);
  S.Linv[0][0] = (a[1][1] * a[2][2] - a[1][2] * a[2][1]) / det;
  S.Linv[0][1] = (a[0][2] * a[2][1] - a[0][1] * a[2][2]) / det;
  S.Linv[0][2] = (a[0][1] * a[1][2] - a[0][2] * a[1][1]) / det;
  S.Linv[1][0] = (a[1][2] * a[2][0] - a[1][0] * a[2][2]) / det;
  S.Linv[1][1] = (a[0][0] * a[2][2] - a[0][2] * a[2][0]) / det;
  S.Linv[1][2] = (a[0][2] * a[1][0] - a[0][0] * a[1][2]) / det;
  S.Linv[2][0] = (a[1][0] * a[2][1] - a[1][1] * a[2][0]) / det;
  S.Linv[2][1] = (a[0][1] * a[2][0] - a[0][0] * a[2][1]) / det;
  S.Linv[2][2] = (a[0][0] * a[1][1] - a[0][1] * a[1][0]) / det;
}

// ------------------------------------------------------------------ Kepler drift with its derivative
static inline void kepler(int i, double dt) {
  const double mu = S.mu[i];
  const double smu = std::sqrt(mu);
  double* q0 = q[i];
  double* w0 = w[i];

  // scalar part: solve x - ecE sin x + esE (1 - cos x) = n dt for the eccentric anomaly increment
  double r0s = 0, v2s = 0, etas = 0;
  for (int d = 0; d < D; d++) { r0s += q0[d] * q0[d]; v2s += w0[d] * w0[d]; etas += q0[d] * w0[d]; }
  r0s = std::sqrt(r0s);
  const double alphas = 2.0 / r0s - v2s / mu;
  const double sas = std::sqrt(alphas);
  const double ns = smu * alphas * sas;
  const double ecEs = 1.0 - r0s * alphas;
  const double esEs = etas * sas / smu;
  const double M = ns * dt;
  double x = M;
  double sh = 0, s = 0, c = 1, omc = 0;
  int it = 0;
  double prev = 1e300;
  for (; it < 30; it++) {
    sh = std::sin(0.5 * x); s = std::sin(x); c = std::cos(x);
    omc = 2.0 * sh * sh;
    const double f = x - ecEs * s + esEs * omc - M;
    const double fp = 1.0 - ecEs * c + esEs * s;
    const double dx = f / fp;
    const double adx = std::fabs(dx);
    if (adx <= 1e-16 * std::fabs(x) || adx >= prev) break;   // converged, or rounding floor reached
    prev = adx;
    x -= dx;
  }
  if (it >= 30) kepler_fail++;
  kepler_iters += it; kepler_calls++;
  // values at the accepted x
  sh = std::sin(0.5 * x); s = std::sin(x); c = std::cos(x); omc = 2.0 * sh * sh;

  if (ncol == 0) {
    const double a = 1.0 / alphas;
    const double r = r0s + a * (ecEs * omc + esEs * s);
    const double fm1 = -(a / r0s) * omc;
    const double g = dt - (x - s) / ns;
    const double fd = -(a * a * ns) * s / (r0s * r);
    const double gm1 = -(a / r) * omc;
    for (int d = 0; d < D; d++) {
      const double qq = q0[d], ww = w0[d];
      q0[d] = qq + (fm1 * qq + g * ww);
      w0[d] = ww + (fd * qq + gm1 * ww);
    }
    return;
  }

  // dual part: identical formulas with partial derivatives in (q0, w0)
  Du Q[D], W[D];
  for (int d = 0; d < D; d++) {
    Q[d] = cst(q0[d]); Q[d].d[d] = 1.0;
    W[d] = cst(w0[d]); W[d].d[D + d] = 1.0;
  }
  Du r0 = cst(0), v2 = cst(0), eta = cst(0);
  for (int d = 0; d < D; d++) { r0 = r0 + Q[d] * Q[d]; v2 = v2 + W[d] * W[d]; eta = eta + Q[d] * W[d]; }
  r0 = dsqrt(r0);
  const Du alpha = 2.0 / r0 - v2 * (1.0 / mu);
  const Du a = 1.0 / alpha;
  const Du sa = dsqrt(alpha);
  const Du n = smu * (alpha * sa);
  const Du ecE = 1.0 - r0 * alpha;
  const Du esE = (eta * sa) * (1.0 / smu);
  // implicit differentiation of Kepler's equation at the converged x
  const Du Fres = (-ecE) * s + esE * omc - n * dt;
  const double Fp = 1.0 - ecE.v * c + esE.v * s;
  Du xd = cst(x), sd = cst(s), omcd = cst(omc), xms = cst(x - s);
  for (int k = 0; k < NS; k++) {
    xd.d[k] = -Fres.d[k] / Fp;
    sd.d[k] = c * xd.d[k];
    omcd.d[k] = s * xd.d[k];
    xms.d[k] = omc * xd.d[k];
  }
  const Du r = r0 + a * (ecE * omcd + esE * sd);
  const Du fm1 = -((a / r0) * omcd);
  const Du g = dt - xms / n;
  const Du fd = -(((a * a) * n) * sd) / (r0 * r);
  const Du gm1 = -((a / r) * omcd);
  Du Q1[D], W1[D];
  for (int d = 0; d < D; d++) {
    Q1[d] = Q[d] + (fm1 * Q[d] + g * W[d]);
    W1[d] = W[d] + (fd * Q[d] + gm1 * W[d]);
  }
  // apply the block derivative to the tangent rows of planet i
  double in[NS][MAXC];
  for (int d = 0; d < D; d++) {
    std::memcpy(in[d], T[i * D + d], sizeof(double) * ncol);
    std::memcpy(in[D + d], T[HALF + i * D + d], sizeof(double) * ncol);
  }
  for (int d = 0; d < D; d++) {
    double* oq = T[i * D + d];
    double* ow = T[HALF + i * D + d];
    for (int col = 0; col < ncol; col++) {
      double aq = 0, aw = 0;
      for (int k = 0; k < NS; k++) { aq += Q1[d].d[k] * in[k][col]; aw += W1[d].d[k] * in[k][col]; }
      oq[col] = aq; ow[col] = aw;
    }
  }
  for (int d = 0; d < D; d++) { q0[d] = Q1[d].v; w0[d] = W1[d].v; }
}

// ------------------------------------------------------------------ T1: q_i += tau sum_{j != i} sigma_j w_j
static inline void drift_T1(double tau) {
  double sum[D];
  for (int d = 0; d < D; d++) {
    sum[d] = 0;
    for (int j = 0; j < NP; j++) sum[d] += S.sigma[j] * w[j][d];
  }
  for (int i = 0; i < NP; i++)
    for (int d = 0; d < D; d++) q[i][d] += tau * (sum[d] - S.sigma[i] * w[i][d]);
  if (ncol == 0) return;
  for (int d = 0; d < D; d++) {
    double tot[MAXC];
    for (int col = 0; col < ncol; col++) {
      double t = 0;
      for (int j = 0; j < NP; j++) t += S.sigma[j] * T[HALF + j * D + d][col];
      tot[col] = t;
    }
    for (int i = 0; i < NP; i++) {
      double* row = T[i * D + d];
      const double* wr = T[HALF + i * D + d];
      const double si = S.sigma[i];
      for (int col = 0; col < ncol; col++) row[col] += tau * (tot[col] - si * wr[col]);
    }
  }
}

// ------------------------------------------------------------------ U1: mutual planetary kick
static inline void kick_U1(double tau) {
  for (int i = 0; i < NP; i++)
    for (int j = i + 1; j < NP; j++) {
      double dv[D], r2 = 0;
      for (int d = 0; d < D; d++) { dv[d] = q[i][d] - q[j][d]; r2 += dv[d] * dv[d]; }
      const double ir = 1.0 / std::sqrt(r2);
      const double ir3 = ir * ir * ir;
      const double ki = -tau * S.kappa * (1.0 + S.c[i]) * S.c[j];   // acts on w_i with +d
      const double kj = -tau * S.kappa * (1.0 + S.c[j]) * S.c[i];   // acts on w_j with -d
      for (int d = 0; d < D; d++) {
        w[i][d] += ki * ir3 * dv[d];
        w[j][d] -= kj * ir3 * dv[d];
      }
      if (ncol == 0) continue;
      // Hessian block Hm = I/r^3 - 3 d d^T / r^5 applied to (dq_i - dq_j)
      const double ir5 = ir3 * ir * ir;
      double Hm[D][D];
      for (int a = 0; a < D; a++)
        for (int b = 0; b < D; b++) Hm[a][b] = (a == b ? ir3 : 0.0) - 3.0 * dv[a] * dv[b] * ir5;
      double diff[D][MAXC];
      for (int b = 0; b < D; b++) {
        const double* ri = T[i * D + b];
        const double* rj = T[j * D + b];
        for (int col = 0; col < ncol; col++) diff[b][col] = ri[col] - rj[col];
      }
      for (int a = 0; a < D; a++) {
        double* wi = T[HALF + i * D + a];
        double* wj = T[HALF + j * D + a];
        for (int col = 0; col < ncol; col++) {
          double h = 0;
          for (int b = 0; b < D; b++) h += Hm[a][b] * diff[b][col];
          wi[col] += ki * h;
          wj[col] -= kj * h;
        }
      }
    }
}

// ------------------------------------------------------------------ splitting step
// A palindromic sequence A(cA[0]) B(dB[0]) A(cA[1]) ... B(dB[nB-1]) A(cA[nB]).
// Schemes 1 to 4 are SABA_n of Laskar and Robutel (2001), with error of order
// eps h^(2n) + eps^2 h^2. Scheme 864 is ABA(8,6,4) of Blanes, Casas, Farres, Laskar, Makazaga and
// Murua (2013), with error of order eps h^8 + eps^2 h^6 + eps^3 h^4 when B is an exact flow. Here B
// is the symmetric product T1 U1 T1, which adds a term of order eps^3 h^2.
static int nB = 4;
static double cA[16], dB[16];

static void setup_scheme(int n) {
  if (n == 1) { nB = 1; cA[0] = cA[1] = 0.5; dB[0] = 1.0; }
  else if (n == 2) {
    nB = 2;
    cA[0] = cA[2] = 0.5 - std::sqrt(3.0) / 6.0; cA[1] = std::sqrt(3.0) / 3.0; dB[0] = dB[1] = 0.5;
  } else if (n == 3) {
    nB = 3;
    cA[0] = cA[3] = 0.5 - std::sqrt(15.0) / 10.0; cA[1] = cA[2] = std::sqrt(15.0) / 10.0;
    dB[0] = dB[2] = 5.0 / 18.0; dB[1] = 4.0 / 9.0;
  } else if (n == 4) {
    nB = 4;
    const double s30 = std::sqrt(30.0);
    const double p = std::sqrt(525.0 + 70.0 * s30), m = std::sqrt(525.0 - 70.0 * s30);
    cA[0] = cA[4] = 0.5 - p / 70.0; cA[1] = cA[3] = (p - m) / 70.0; cA[2] = m / 35.0;
    dB[0] = dB[3] = 0.25 - s30 / 72.0; dB[1] = dB[2] = 0.25 + s30 / 72.0;
  } else if (n == 864) {
    nB = 7;
    const double a[4] = {0.0711334264982231177779387300061549964174, 0.241153427956640098736487795326289649618,
                         0.521411761772814789212136078067994229991, -0.333698616227678005726562603400438876027};
    const double b[3] = {0.183083687472197221961703757166430291072, 0.310782859898574869507522291054262796375,
                         -0.0265646185119588006972121379164987592663};
    for (int k = 0; k < 4; k++) cA[k] = cA[7 - k] = a[k];
    for (int k = 0; k < 3; k++) dB[k] = dB[6 - k] = b[k];
    dB[3] = 1.0 - 2.0 * (b[0] + b[1] + b[2]);
  } else { std::fprintf(stderr, "unsupported scheme %d\n", n); std::exit(2); }
}

static inline void step(double h) {
  for (int k = 0; k < nB; k++) {
    const double ta = cA[k] * h;
    for (int i = 0; i < NP; i++) kepler(i, ta);
    const double tb = dB[k] * h;
    drift_T1(0.5 * tb);
    kick_U1(tb);
    drift_T1(0.5 * tb);
  }
  const double ta = cA[nB] * h;
  for (int i = 0; i < NP; i++) kepler(i, ta);
}

// ------------------------------------------------------------------ diagnostics
static double energy() {
  double e = 0;
  for (int i = 0; i < NP; i++) {
    double r2 = 0, v2 = 0;
    for (int d = 0; d < D; d++) { r2 += q[i][d] * q[i][d]; v2 += w[i][d] * w[i][d]; }
    e += S.beta[i] * (0.5 * v2 - S.mu[i] / std::sqrt(r2));
  }
  for (int i = 0; i < NP; i++)
    for (int j = i + 1; j < NP; j++) {
      double r2 = 0, ww = 0;
      for (int d = 0; d < D; d++) { const double x = q[i][d] - q[j][d]; r2 += x * x; ww += w[i][d] * w[j][d]; }
      e += S.beta[i] * S.beta[j] * ww / S.kappa - S.kappa * S.kappa * S.c[i] * S.c[j] / std::sqrt(r2);
    }
  return e;
}
static double angmom_z() {   // z component (the only one in the plane; also reported in space)
  double l = 0;
  for (int i = 0; i < NP; i++) l += S.beta[i] * (q[i][0] * w[i][1] - q[i][1] * w[i][0]);
  return l;
}

struct Extremes {
  double amin[NP], amax[NP], emin[NP], emax[NP], rmin[NP], dmin[NP];   // dmin: pairs (0,1),(0,2),(1,2)
  void reset() {
    for (int i = 0; i < NP; i++) { amin[i] = emin[i] = rmin[i] = dmin[i] = 1e300; amax[i] = emax[i] = -1e300; }
  }
  void merge(const Extremes& o) {
    for (int i = 0; i < NP; i++) {
      amin[i] = std::fmin(amin[i], o.amin[i]); amax[i] = std::fmax(amax[i], o.amax[i]);
      emin[i] = std::fmin(emin[i], o.emin[i]); emax[i] = std::fmax(emax[i], o.emax[i]);
      rmin[i] = std::fmin(rmin[i], o.rmin[i]); dmin[i] = std::fmin(dmin[i], o.dmin[i]);
    }
  }
};

// physical osculating elements from q and the Sun-relative velocity, gamma_i = kappa (1 + c_i)
static inline void observe(Extremes& X) {
  double v[NP][D];
  for (int d = 0; d < D; d++)
    for (int i = 0; i < NP; i++) {
      double t = 0;
      for (int j = 0; j < NP; j++) t += S.L[i][j] * w[j][d];
      v[i][d] = t;
    }
  for (int i = 0; i < NP; i++) {
    double r2 = 0, v2 = 0, rv = 0;
    for (int d = 0; d < D; d++) { r2 += q[i][d] * q[i][d]; v2 += v[i][d] * v[i][d]; rv += q[i][d] * v[i][d]; }
    const double r = std::sqrt(r2);
    const double inva = 2.0 / r - v2 / S.mu[i];
    const double a = 1.0 / inva;
    const double h2 = r2 * v2 - rv * rv;                 // |q x v|^2
    double e2 = 1.0 - h2 * inva / S.mu[i];
    if (e2 < 0) e2 = 0;
    const double e = std::sqrt(e2);
    if (a < X.amin[i]) X.amin[i] = a;
    if (a > X.amax[i]) X.amax[i] = a;
    if (e < X.emin[i]) X.emin[i] = e;
    if (e > X.emax[i]) X.emax[i] = e;
    if (r < X.rmin[i]) X.rmin[i] = r;
  }
  int p = 0;
  for (int i = 0; i < NP; i++)
    for (int j = i + 1; j < NP; j++, p++) {
      double r2 = 0;
      for (int d = 0; d < D; d++) { const double x = q[i][d] - q[j][d]; r2 += x * x; }
      const double r = std::sqrt(r2);
      if (r < X.dmin[p]) X.dmin[p] = r;
    }
}

// Physical frame and inverse. Fp = Lambda F, Gp = (W^T Omega) Lambda^{-1}.
static double Fp[K][K], Gp[K][K];
static inline void frames() {
  for (int r = 0; r < HALF; r++)
    for (int col = 0; col < K; col++) Fp[r][col] = T[r][col];
  for (int i = 0; i < NP; i++)
    for (int d = 0; d < D; d++) {
      double* out = Fp[HALF + i * D + d];
      for (int col = 0; col < K; col++) {
        double t = 0;
        for (int j = 0; j < NP; j++) t += S.L[i][j] * T[HALF + j * D + d][col];
        out[col] = t;
      }
    }
  // Gp[i][q-col a] = -beta_a W[w-row a][i];  Gp[i][v-col (j,d)] = sum_k beta_k W[q-row (k,d)][i] Linv[k][j]
  for (int pl = 0; pl < NP; pl++)
    for (int d = 0; d < D; d++) {
      const int a = pl * D + d;
      const double b = S.beta[pl];
      const double* wr = T[HALF + a] + K;
      for (int i = 0; i < K; i++) Gp[i][a] = -b * wr[i];
    }
  for (int j = 0; j < NP; j++)
    for (int d = 0; d < D; d++) {
      const int a = HALF + j * D + d;
      for (int i = 0; i < K; i++) {
        double t = 0;
        for (int k = 0; k < NP; k++) t += S.beta[k] * S.Linv[k][j] * T[k * D + d][K + i];
        Gp[i][a] = t;
      }
    }
}

// ------------------------------------------------------------------ input
static std::vector<double> read_vals(FILE* f, int n) {
  std::vector<double> v(n);
  char buf[128];
  for (int k = 0; k < n; k++) {
    if (std::fscanf(f, "%127s", buf) != 1) { std::fprintf(stderr, "input truncated\n"); std::exit(2); }
    v[k] = std::strtod(buf, nullptr);
  }
  return v;
}

int main(int argc, char** argv) {
  if (argc < 3) { std::fprintf(stderr, "usage: %s input prefix\n", argv[0]); return 2; }
  FILE* f = std::fopen(argv[1], "r");
  if (!f) { std::perror("input"); return 2; }
  int dim, scheme, sample_every;
  long nblocks, spb;
  char key[64];
  double h = 0, kappa = 0;
  std::vector<double> cv, qv, wv, tv;
  while (std::fscanf(f, "%63s", key) == 1) {
    std::string k(key);
    if (k == "dim") { if (std::fscanf(f, "%d", &dim) != 1) return 2; if (dim != D) { std::fprintf(stderr, "dim mismatch\n"); return 2; } }
    else if (k == "scheme") { if (std::fscanf(f, "%d", &scheme) != 1) return 2; }
    else if (k == "h") h = read_vals(f, 1)[0];
    else if (k == "kappa") kappa = read_vals(f, 1)[0];
    else if (k == "nblocks") { if (std::fscanf(f, "%ld", &nblocks) != 1) return 2; }
    else if (k == "steps_per_block") { if (std::fscanf(f, "%ld", &spb) != 1) return 2; }
    else if (k == "sample_every") { if (std::fscanf(f, "%d", &sample_every) != 1) return 2; }
    else if (k == "ncol") { if (std::fscanf(f, "%d", &ncol) != 1) return 2; }
    else if (k == "c") cv = read_vals(f, NP);
    else if (k == "q") qv = read_vals(f, HALF);
    else if (k == "w") wv = read_vals(f, HALF);
    else if (k == "T") tv = read_vals(f, K * ncol);
    else { std::fprintf(stderr, "unknown key %s\n", key); return 2; }
  }
  std::fclose(f);
  if (ncol != 0 && ncol != MAXC) { std::fprintf(stderr, "ncol must be 0 or %d\n", MAXC); return 2; }
  setup_system(kappa, cv.data());
  setup_scheme(scheme);
  for (int i = 0; i < NP; i++)
    for (int d = 0; d < D; d++) { q[i][d] = qv[i * D + d]; w[i][d] = wv[i * D + d]; }
  for (int r = 0; r < K; r++)
    for (int col = 0; col < ncol; col++) T[r][col] = tv[r * ncol + col];

  std::string prefix(argv[2]);
  // The per-block text file is large for long orbit-only runs; SJSU_NO_BLOCKS=1 suppresses it.
  FILE* fb = std::getenv("SJSU_NO_BLOCKS") ? nullptr : std::fopen((prefix + ".blocks.txt").c_str(), "w");
  FILE* fs = (ncol && sample_every > 0) ? std::fopen((prefix + ".samples.bin").c_str(), "wb") : nullptr;
  FILE* fst = std::fopen((prefix + ".states.bin").c_str(), "wb");

  const double E0 = energy(), L0 = angmom_z();
  static double Fmax[K][K], Gmax[K][K], Growmax[K], Frowmax[K];
  for (int r = 0; r < K; r++) { Growmax[r] = Frowmax[r] = 0; for (int col = 0; col < K; col++) Fmax[r][col] = Gmax[r][col] = 0; }
  Extremes all; all.reset();
  double Ball = 0, Call = 0, defect_all = 0, dE_all = 0;

  // time zero counts as a vertex
  { Extremes X; X.reset(); observe(X); all.merge(X); }
  if (ncol) {
    frames();
    for (int r = 0; r < K; r++) {
      double sf = 0, sg = 0;
      for (int col = 0; col < K; col++) {
        const double af = std::fabs(Fp[r][col]), ag = std::fabs(Gp[r][col]);
        sf += af; sg += ag;
        if (af > Fmax[r][col]) Fmax[r][col] = af;
        if (ag > Gmax[r][col]) Gmax[r][col] = ag;
      }
      if (sf > Frowmax[r]) Frowmax[r] = sf;
      if (sg > Growmax[r]) Growmax[r] = sg;
      if (sf > Ball) Ball = sf;
      if (sg > Call) Call = sg;
    }
    if (fs) { std::fwrite(Fp, sizeof(double), K * K, fs); std::fwrite(Gp, sizeof(double), K * K, fs); }
  }
  { double t0 = 0; std::fwrite(&t0, sizeof(double), 1, fst); std::fwrite(q, sizeof(double), HALF, fst); std::fwrite(w, sizeof(double), HALF, fst); }

  for (long b = 0; b < nblocks; b++) {
    Extremes X; X.reset();
    double Bb = 0, Cb = 0;
    for (long sidx = 0; sidx < spb; sidx++) {
      step(h);
      observe(X);
      if (ncol) {
        frames();
        for (int r = 0; r < K; r++) {
          double sf = 0, sg = 0;
          for (int col = 0; col < K; col++) {
            const double af = std::fabs(Fp[r][col]), ag = std::fabs(Gp[r][col]);
            sf += af; sg += ag;
            if (af > Fmax[r][col]) Fmax[r][col] = af;
            if (ag > Gmax[r][col]) Gmax[r][col] = ag;
          }
          if (sf > Frowmax[r]) Frowmax[r] = sf;
          if (sg > Growmax[r]) Growmax[r] = sg;
          if (sf > Bb) Bb = sf;
          if (sg > Cb) Cb = sg;
        }
      }
    }
    all.merge(X);
    if (Bb > Ball) Ball = Bb;
    if (Cb > Call) Call = Cb;
    const double t = h * (double)((b + 1) * spb);
    const double dE = (energy() - E0) / std::fabs(E0), dL = (angmom_z() - L0) / std::fabs(L0);
    if (std::fabs(dE) > dE_all) dE_all = std::fabs(dE);
    double defect = 0;
    if (ncol) {
      for (int r = 0; r < K; r++)
        for (int col = 0; col < K; col++) {
          double t2 = 0;
          for (int k = 0; k < K; k++) t2 += Gp[r][k] * Fp[k][col];
          const double e = std::fabs(t2 - (r == col ? 1.0 : 0.0));
          if (e > defect) defect = e;
        }
      if (defect > defect_all) defect_all = defect;
      if (fs && (b + 1) % sample_every == 0) {
        std::fwrite(Fp, sizeof(double), K * K, fs); std::fwrite(Gp, sizeof(double), K * K, fs);
      }
    }
    std::fwrite(&t, sizeof(double), 1, fst); std::fwrite(q, sizeof(double), HALF, fst); std::fwrite(w, sizeof(double), HALF, fst);
    if (fb) {
      std::fprintf(fb, "%.17g", t);
      for (int i = 0; i < NP; i++) std::fprintf(fb, " %.10g %.10g %.10g %.10g", X.amin[i], X.amax[i], X.emin[i], X.emax[i]);
      for (int i = 0; i < NP; i++) std::fprintf(fb, " %.10g", X.rmin[i]);
      for (int i = 0; i < NP; i++) std::fprintf(fb, " %.10g", X.dmin[i]);
      std::fprintf(fb, " %.10g %.10g %.6e %.6e %.6e\n", Bb, Cb, dE, dL, defect);
    }
  }
  if (fb) std::fclose(fb);
  if (fs) std::fclose(fs);
  std::fclose(fst);

  FILE* fo = std::fopen((prefix + ".summary.txt").c_str(), "w");
  std::fprintf(fo, "dim %d\nscheme %d\nh %.17g\nyears %.17g\nsteps %ld\n", D, scheme, h, h * (double)(nblocks * spb), nblocks * spb);
  std::fprintf(fo, "B %.17g\nC %.17g\ndefect %.6e\ndE %.6e\n", Ball, Call, defect_all, dE_all);
  std::fprintf(fo, "kepler_mean_iters %.4f\nkepler_fail %ld\n", kepler_calls ? (double)kepler_iters / (double)kepler_calls : 0.0, kepler_fail);
  for (int i = 0; i < NP; i++)
    std::fprintf(fo, "planet %d %.12g %.12g %.12g %.12g %.12g\n", i, all.amin[i], all.amax[i], all.emin[i], all.emax[i], all.rmin[i]);
  std::fprintf(fo, "pairs %.12g %.12g %.12g\n", all.dmin[0], all.dmin[1], all.dmin[2]);
  if (ncol) {
    std::fprintf(fo, "Frowmax"); for (int r = 0; r < K; r++) std::fprintf(fo, " %.17g", Frowmax[r]); std::fprintf(fo, "\n");
    std::fprintf(fo, "Growmax"); for (int r = 0; r < K; r++) std::fprintf(fo, " %.17g", Growmax[r]); std::fprintf(fo, "\n");
    for (int r = 0; r < K; r++) { std::fprintf(fo, "Fmax"); for (int col = 0; col < K; col++) std::fprintf(fo, " %.17g", Fmax[r][col]); std::fprintf(fo, "\n"); }
    for (int r = 0; r < K; r++) { std::fprintf(fo, "Gmax"); for (int col = 0; col < K; col++) std::fprintf(fo, " %.17g", Gmax[r][col]); std::fprintf(fo, "\n"); }
    frames();
    for (int r = 0; r < K; r++) { std::fprintf(fo, "Fend"); for (int col = 0; col < K; col++) std::fprintf(fo, " %.17g", Fp[r][col]); std::fprintf(fo, "\n"); }
    for (int r = 0; r < K; r++) { std::fprintf(fo, "Gend"); for (int col = 0; col < K; col++) std::fprintf(fo, " %.17g", Gp[r][col]); std::fprintf(fo, "\n"); }
  }
  std::fclose(fo);
  return 0;
}
