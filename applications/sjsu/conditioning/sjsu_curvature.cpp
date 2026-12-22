// Second variation along the planar Sun-Jupiter-Saturn-Uranus orbit.
//
// Floating-point (binary64) experiment, not a validated computation. It follows the quadratic
// chart of the moving-frame note,
//
//     x(t; w) = X(t) + Y(t) w + Z(t)[w, w] + O(w^3),
//
// through the same symplectic map as sjsu_tangent.cpp (same variables, same splitting). For each
// factor m of the map
//
//     Y <- Dm Y,      Z[a,b] <- Dm Z[a,b] + (1/2) D^2 m [Y_a, Y_b],
//
// with Y taken before the factor. Z is stored as a symmetric tensor for the 78 pairs a <= b.
// The norm H of Z is the largest sum over ordered pairs of absolute values in one row, in physical
// (q, v) coordinates, as in the note.
//
// Build:  clang++ -O3 -mcpu=native -std=c++17 -o sjsu_curvature sjsu_curvature.cpp
// Usage:  sjsu_curvature <input file> <output prefix>

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

static const int D = 2, NP = 3, HALF = 6, K = 12, NS = 4, NPAIR = 78;
static const int HI[4][4] = {{0, 1, 2, 3}, {1, 4, 5, 6}, {2, 5, 7, 8}, {3, 6, 8, 9}};

// ------------------------------------------------------------------ second-order dual numbers
struct D2 {
  double v, g[NS], h[10];
};
static inline D2 cst(double a) { D2 r; r.v = a; for (int k = 0; k < NS; k++) r.g[k] = 0; for (int k = 0; k < 10; k++) r.h[k] = 0; return r; }
static inline D2 var(double a, int i) { D2 r = cst(a); r.g[i] = 1.0; return r; }
static inline D2 operator+(const D2& a, const D2& b) { D2 r; r.v = a.v + b.v; for (int k = 0; k < NS; k++) r.g[k] = a.g[k] + b.g[k]; for (int k = 0; k < 10; k++) r.h[k] = a.h[k] + b.h[k]; return r; }
static inline D2 operator-(const D2& a, const D2& b) { D2 r; r.v = a.v - b.v; for (int k = 0; k < NS; k++) r.g[k] = a.g[k] - b.g[k]; for (int k = 0; k < 10; k++) r.h[k] = a.h[k] - b.h[k]; return r; }
static inline D2 operator-(const D2& a) { D2 r; r.v = -a.v; for (int k = 0; k < NS; k++) r.g[k] = -a.g[k]; for (int k = 0; k < 10; k++) r.h[k] = -a.h[k]; return r; }
static inline D2 operator*(double a, const D2& b) { D2 r; r.v = a * b.v; for (int k = 0; k < NS; k++) r.g[k] = a * b.g[k]; for (int k = 0; k < 10; k++) r.h[k] = a * b.h[k]; return r; }
static inline D2 operator*(const D2& b, double a) { return a * b; }
static inline D2 operator+(const D2& b, double a) { D2 r = b; r.v += a; return r; }
static inline D2 operator+(double a, const D2& b) { D2 r = b; r.v += a; return r; }
static inline D2 operator-(double a, const D2& b) { D2 r = -b; r.v += a; return r; }
static inline D2 operator-(const D2& b, double a) { D2 r = b; r.v -= a; return r; }
static inline D2 operator*(const D2& a, const D2& b) {
  D2 r; r.v = a.v * b.v;
  for (int k = 0; k < NS; k++) r.g[k] = a.g[k] * b.v + a.v * b.g[k];
  for (int k = 0; k < NS; k++)
    for (int l = k; l < NS; l++)
      r.h[HI[k][l]] = a.h[HI[k][l]] * b.v + a.v * b.h[HI[k][l]] + a.g[k] * b.g[l] + a.g[l] * b.g[k];
  return r;
}
// f(u) with f, f', f'' evaluated at u.v; h holds second partial derivatives
static inline D2 chain(const D2& u, double f, double f1, double f2) {
  D2 r; r.v = f;
  for (int k = 0; k < NS; k++) r.g[k] = f1 * u.g[k];
  for (int k = 0; k < NS; k++)
    for (int l = k; l < NS; l++) r.h[HI[k][l]] = f1 * u.h[HI[k][l]] + f2 * u.g[k] * u.g[l];
  return r;
}
static inline D2 inv(const D2& b) { const double i = 1.0 / b.v; return chain(b, i, -i * i, 2.0 * i * i * i); }
static inline D2 dsqrt(const D2& a) { const double s = std::sqrt(a.v); return chain(a, s, 0.5 / s, -0.25 / (s * a.v)); }
static inline D2 dsin(const D2& a) { const double s = std::sin(a.v), c = std::cos(a.v); return chain(a, s, c, -s); }
static inline D2 dcos(const D2& a) { const double s = std::sin(a.v), c = std::cos(a.v); return chain(a, c, -s, -c); }

// ------------------------------------------------------------------ system and state
struct System {
  double kappa;
  double c[NP], mu[NP], sigma[NP];
  double L[NP][NP];
};
static System S;
static double q[NP][D], w[NP][D];
static double Y[K][K];          // rows: q block then w block
static double Z[K][NPAIR];
static int PA[NPAIR], PB[NPAIR];
static long kepler_fail = 0;

static void setup_system(double kappa, const double* c) {
  S.kappa = kappa;
  for (int i = 0; i < NP; i++) { S.c[i] = c[i]; S.mu[i] = kappa * (1.0 + c[i]); S.sigma[i] = c[i] / (1.0 + c[i]); }
  for (int i = 0; i < NP; i++)
    for (int j = 0; j < NP; j++) S.L[i][j] = (i == j ? 1.0 / (1.0 + c[i]) : 0.0) + S.sigma[j];
  int p = 0;
  for (int a = 0; a < K; a++)
    for (int b = a; b < K; b++, p++) { PA[p] = a; PB[p] = b; }
}

// ------------------------------------------------------------------ Kepler drift with two derivatives
static inline void kepler(int i, double dt) {
  const double mu = S.mu[i], smu = std::sqrt(mu);
  double* q0 = q[i];
  double* w0 = w[i];
  // scalar solve of x - ecE sin x + esE (1 - cos x) = n dt, as in sjsu_tangent.cpp
  double r0s = 0, v2s = 0, etas = 0;
  for (int d = 0; d < D; d++) { r0s += q0[d] * q0[d]; v2s += w0[d] * w0[d]; etas += q0[d] * w0[d]; }
  r0s = std::sqrt(r0s);
  const double alphas = 2.0 / r0s - v2s / mu, sas = std::sqrt(alphas);
  const double ns = smu * alphas * sas, ecEs = 1.0 - r0s * alphas, esEs = etas * sas / smu, M = ns * dt;
  double x = M, prev = 1e300;
  int it = 0;
  for (; it < 30; it++) {
    const double sh = std::sin(0.5 * x), s = std::sin(x), c = std::cos(x);
    const double f = x - ecEs * s + esEs * 2.0 * sh * sh - M, fp = 1.0 - ecEs * c + esEs * s;
    const double dx = f / fp, adx = std::fabs(dx);
    if (adx <= 1e-16 * std::fabs(x) || adx >= prev) break;
    prev = adx;
    x -= dx;
  }
  if (it >= 30) kepler_fail++;

  D2 Q[D], W[D];
  for (int d = 0; d < D; d++) { Q[d] = var(q0[d], d); W[d] = var(w0[d], D + d); }
  const D2 r0 = dsqrt(Q[0] * Q[0] + Q[1] * Q[1]);
  const D2 v2 = W[0] * W[0] + W[1] * W[1];
  const D2 eta = Q[0] * W[0] + Q[1] * W[1];
  const D2 ir0 = inv(r0);
  const D2 alpha = 2.0 * ir0 - v2 * (1.0 / mu);
  const D2 a = inv(alpha), sa = dsqrt(alpha);
  const D2 n = smu * (alpha * sa);
  const D2 ecE = 1.0 - r0 * alpha;
  const D2 esE = (eta * sa) * (1.0 / smu);
  // Two Newton steps in dual arithmetic from the converged value give x to second order.
  // The value of X stays at the converged x, so its sine and cosine are computed once.
  const double sx = std::sin(x), cx = std::cos(x);
  D2 X = cst(x);
  for (int pass = 0; pass < 2; pass++) {
    const D2 s = chain(X, sx, cx, -sx), c = chain(X, cx, -sx, -cx);
    const D2 F = X - ecE * s + esE * (1.0 - c) - n * dt;
    const D2 Fp = 1.0 - ecE * c + esE * s;
    const double keep = X.v;
    X = X - F * inv(Fp);
    X.v = keep;                       // the value is already converged
  }
  const D2 s = chain(X, sx, cx, -sx);
  D2 omc = 1.0 - chain(X, cx, -sx, -cx);
  { const double sh = std::sin(0.5 * x); omc.v = 2.0 * sh * sh; }
  const D2 r = r0 + a * (ecE * omc + esE * s);
  const D2 fm1 = -((a * ir0) * omc);
  const D2 g = dt - (X - s) * inv(n);
  const D2 fd = -(((a * a) * n) * s) * inv(r0 * r);
  const D2 gm1 = -((a * inv(r)) * omc);
  D2 out[NS];
  for (int d = 0; d < D; d++) {
    out[d] = Q[d] + (fm1 * Q[d] + g * W[d]);
    out[D + d] = W[d] + (fd * Q[d] + gm1 * W[d]);
  }
  // rows of planet i: local order (q_x, q_y, w_x, w_y)
  int rows[NS];
  for (int d = 0; d < D; d++) { rows[d] = i * D + d; rows[D + d] = HALF + i * D + d; }
  double Yin[NS][K], Zin[NS][NPAIR];
  for (int k = 0; k < NS; k++) { std::memcpy(Yin[k], Y[rows[k]], sizeof(double) * K); std::memcpy(Zin[k], Z[rows[k]], sizeof(double) * NPAIR); }
  for (int o = 0; o < NS; o++) {
    const D2& m = out[o];
    double* yo = Y[rows[o]];
    double* zo = Z[rows[o]];
    for (int col = 0; col < K; col++) {
      double t = 0;
      for (int k = 0; k < NS; k++) t += m.g[k] * Yin[k][col];
      yo[col] = t;
    }
    // HY[k][col] = sum_l H[k][l] Yin[l][col]
    double HY[NS][K];
    for (int k = 0; k < NS; k++)
      for (int col = 0; col < K; col++) {
        double t = 0;
        for (int l = 0; l < NS; l++) t += m.h[HI[k][l]] * Yin[l][col];
        HY[k][col] = t;
      }
    // pairs are stored in the order a <= b, so for fixed a the index runs over consecutive b
    const double g0 = m.g[0], g1 = m.g[1], g2 = m.g[2], g3 = m.g[3];
    for (int p = 0; p < NPAIR; p++) zo[p] = g0 * Zin[0][p] + g1 * Zin[1][p] + g2 * Zin[2][p] + g3 * Zin[3][p];
    int p = 0;
    for (int ca = 0; ca < K; ca++) {
      const double y0 = 0.5 * Yin[0][ca], y1 = 0.5 * Yin[1][ca], y2 = 0.5 * Yin[2][ca], y3 = 0.5 * Yin[3][ca];
      for (int cb = ca; cb < K; cb++, p++) zo[p] += y0 * HY[0][cb] + y1 * HY[1][cb] + y2 * HY[2][cb] + y3 * HY[3][cb];
    }
  }
  for (int d = 0; d < D; d++) { q0[d] = out[d].v; w0[d] = out[D + d].v; }
}

// ------------------------------------------------------------------ T1: q_i += tau sum_{j != i} sigma_j w_j (linear)
static inline void drift_T1(double tau) {
  double sum[D];
  for (int d = 0; d < D; d++) { sum[d] = 0; for (int j = 0; j < NP; j++) sum[d] += S.sigma[j] * w[j][d]; }
  for (int i = 0; i < NP; i++)
    for (int d = 0; d < D; d++) q[i][d] += tau * (sum[d] - S.sigma[i] * w[i][d]);
  for (int d = 0; d < D; d++) {
    double ty[K], tz[NPAIR];
    for (int col = 0; col < K; col++) { double t = 0; for (int j = 0; j < NP; j++) t += S.sigma[j] * Y[HALF + j * D + d][col]; ty[col] = t; }
    for (int p = 0; p < NPAIR; p++) { double t = 0; for (int j = 0; j < NP; j++) t += S.sigma[j] * Z[HALF + j * D + d][p]; tz[p] = t; }
    for (int i = 0; i < NP; i++) {
      const double si = S.sigma[i];
      double* yr = Y[i * D + d]; const double* yw = Y[HALF + i * D + d];
      for (int col = 0; col < K; col++) yr[col] += tau * (ty[col] - si * yw[col]);
      double* zr = Z[i * D + d]; const double* zw = Z[HALF + i * D + d];
      for (int p = 0; p < NPAIR; p++) zr[p] += tau * (tz[p] - si * zw[p]);
    }
  }
}

// ------------------------------------------------------------------ U1: mutual planetary kick
// f(d) = d / r^3,  Df = I/r^3 - 3 d d^T / r^5,
// D^2 f[u, v] = -3 ((d.u) v + (d.v) u + (u.v) d) / r^5 + 15 (d.u)(d.v) d / r^7.
static inline void kick_U1(double tau) {
  for (int i = 0; i < NP; i++)
    for (int j = i + 1; j < NP; j++) {
      double dv[D], r2 = 0;
      for (int d = 0; d < D; d++) { dv[d] = q[i][d] - q[j][d]; r2 += dv[d] * dv[d]; }
      const double ir = 1.0 / std::sqrt(r2), ir2 = ir * ir, ir3 = ir * ir2, ir5 = ir3 * ir2, ir7 = ir5 * ir2;
      const double ki = -tau * S.kappa * (1.0 + S.c[i]) * S.c[j];
      const double kj = -tau * S.kappa * (1.0 + S.c[j]) * S.c[i];
      for (int d = 0; d < D; d++) { w[i][d] += ki * ir3 * dv[d]; w[j][d] -= kj * ir3 * dv[d]; }
      double Hm[D][D];
      for (int a = 0; a < D; a++)
        for (int b = 0; b < D; b++) Hm[a][b] = (a == b ? ir3 : 0.0) - 3.0 * dv[a] * dv[b] * ir5;
      double u[D][K], du[K];
      for (int b = 0; b < D; b++)
        for (int col = 0; col < K; col++) u[b][col] = Y[i * D + b][col] - Y[j * D + b][col];
      for (int col = 0; col < K; col++) du[col] = dv[0] * u[0][col] + dv[1] * u[1][col];
      // second-order part first (uses the position rows, which the kick does not change)
      {
        const double* zi0 = Z[i * D]; const double* zi1 = Z[i * D + 1];
        const double* zj0 = Z[j * D]; const double* zj1 = Z[j * D + 1];
        double t0[NPAIR], t1[NPAIR];
        const double m3 = -3.0 * ir5, p15 = 15.0 * ir7;
        int p = 0;
        for (int ca = 0; ca < K; ca++) {
          const double ua0 = u[0][ca], ua1 = u[1][ca], dua = du[ca];
          for (int cb = ca; cb < K; cb++, p++) {
            const double uv = ua0 * u[0][cb] + ua1 * u[1][cb];
            const double along = m3 * uv + p15 * dua * du[cb];        // the part along d
            const double s0 = m3 * (dua * u[0][cb] + du[cb] * ua0) + along * dv[0];
            const double s1 = m3 * (dua * u[1][cb] + du[cb] * ua1) + along * dv[1];
            const double zd0 = zi0[p] - zj0[p], zd1 = zi1[p] - zj1[p];
            t0[p] = Hm[0][0] * zd0 + Hm[0][1] * zd1 + 0.5 * s0;
            t1[p] = Hm[1][0] * zd0 + Hm[1][1] * zd1 + 0.5 * s1;
          }
        }
        double* wi0 = Z[HALF + i * D]; double* wi1 = Z[HALF + i * D + 1];
        double* wj0 = Z[HALF + j * D]; double* wj1 = Z[HALF + j * D + 1];
        for (int pp = 0; pp < NPAIR; pp++) { wi0[pp] += ki * t0[pp]; wi1[pp] += ki * t1[pp]; wj0[pp] -= kj * t0[pp]; wj1[pp] -= kj * t1[pp]; }
      }
      for (int a = 0; a < D; a++) {
        double* wi = Y[HALF + i * D + a];
        double* wj = Y[HALF + j * D + a];
        for (int col = 0; col < K; col++) {
          const double t = Hm[a][0] * u[0][col] + Hm[a][1] * u[1][col];
          wi[col] += ki * t;
          wj[col] -= kj * t;
        }
      }
    }
}

// ------------------------------------------------------------------ splitting step (as in sjsu_tangent.cpp)
static int nB = 4;
static double cA[16], dB[16];

static void setup_scheme(int n) {
  if (n == 4) {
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

// ------------------------------------------------------------------ physical coordinates and norms
static double Fp[K][K], Zp[K][NPAIR];
static inline void physical() {
  for (int r = 0; r < HALF; r++) { std::memcpy(Fp[r], Y[r], sizeof(double) * K); std::memcpy(Zp[r], Z[r], sizeof(double) * NPAIR); }
  for (int i = 0; i < NP; i++)
    for (int d = 0; d < D; d++) {
      double* fo = Fp[HALF + i * D + d];
      double* zo = Zp[HALF + i * D + d];
      for (int col = 0; col < K; col++) { double t = 0; for (int j = 0; j < NP; j++) t += S.L[i][j] * Y[HALF + j * D + d][col]; fo[col] = t; }
      for (int p = 0; p < NPAIR; p++) { double t = 0; for (int j = 0; j < NP; j++) t += S.L[i][j] * Z[HALF + j * D + d][p]; zo[p] = t; }
    }
}
static inline void norms(double& B, double& H, double* Hrow) {
  B = 0; H = 0;
  for (int r = 0; r < K; r++) {
    double sf = 0, sz = 0;
    for (int col = 0; col < K; col++) sf += std::fabs(Fp[r][col]);
    for (int p = 0; p < NPAIR; p++) sz += (PA[p] == PB[p] ? 1.0 : 2.0) * std::fabs(Zp[r][p]);
    if (sf > B) B = sf;
    if (sz > H) H = sz;
    if (Hrow && sz > Hrow[r]) Hrow[r] = sz;
  }
}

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
  int scheme = 864;
  long nblocks = 0, spb = 0, restart_every = 0;
  char key[64];
  double h = 0, kappa = 0;
  std::vector<double> cv, qv, wv, yv, zv;
  while (std::fscanf(f, "%63s", key) == 1) {
    std::string k(key);
    if (k == "scheme") { if (std::fscanf(f, "%d", &scheme) != 1) return 2; }
    else if (k == "h") h = read_vals(f, 1)[0];
    else if (k == "kappa") kappa = read_vals(f, 1)[0];
    else if (k == "nblocks") { if (std::fscanf(f, "%ld", &nblocks) != 1) return 2; }
    else if (k == "steps_per_block") { if (std::fscanf(f, "%ld", &spb) != 1) return 2; }
    else if (k == "restart_every") { if (std::fscanf(f, "%ld", &restart_every) != 1) return 2; }
    else if (k == "c") cv = read_vals(f, NP);
    else if (k == "q") qv = read_vals(f, HALF);
    else if (k == "w") wv = read_vals(f, HALF);
    else if (k == "Y") yv = read_vals(f, K * K);
    else if (k == "Z") zv = read_vals(f, K * NPAIR);
    else { std::fprintf(stderr, "unknown key %s\n", key); return 2; }
  }
  std::fclose(f);
  setup_system(kappa, cv.data());
  setup_scheme(scheme);
  for (int i = 0; i < NP; i++)
    for (int d = 0; d < D; d++) { q[i][d] = qv[i * D + d]; w[i][d] = wv[i * D + d]; }
  for (int r = 0; r < K; r++) {
    for (int col = 0; col < K; col++) Y[r][col] = yv[r * K + col];
    for (int p = 0; p < NPAIR; p++) Z[r][p] = zv.empty() ? 0.0 : zv[r * NPAIR + p];
  }
  std::string prefix(argv[2]);
  FILE* fs = std::fopen((prefix + ".samples.bin").c_str(), "wb");
  FILE* fb = std::fopen((prefix + ".blocks.txt").c_str(), "w");
  // every restart_every blocks: time, then q, w, Y, Z exactly as the program holds them
  FILE* fr = restart_every > 0 ? std::fopen((prefix + ".restart.bin").c_str(), "wb") : nullptr;
  double Ball = 0, Hall = 0, Hrow[K];
  for (int r = 0; r < K; r++) Hrow[r] = 0;
  physical();
  { double B, H; norms(B, H, Hrow); Ball = B; Hall = H; }
  { double t0 = 0; std::fwrite(&t0, sizeof(double), 1, fs); std::fwrite(Fp, sizeof(double), K * K, fs); std::fwrite(Zp, sizeof(double), K * NPAIR, fs); }
  for (long b = 0; b < nblocks; b++) {
    double Bb = 0, Hb = 0;
    for (long sidx = 0; sidx < spb; sidx++) {
      step(h);
      physical();
      double B, H;
      norms(B, H, Hrow);
      if (B > Bb) Bb = B;
      if (H > Hb) Hb = H;
    }
    if (Bb > Ball) Ball = Bb;
    if (Hb > Hall) Hall = Hb;
    const double t = h * (double)((b + 1) * spb);
    std::fwrite(&t, sizeof(double), 1, fs); std::fwrite(Fp, sizeof(double), K * K, fs); std::fwrite(Zp, sizeof(double), K * NPAIR, fs);
    std::fprintf(fb, "%.17g %.10g %.10g\n", t, Bb, Hb);
    if (fr && (b + 1) % restart_every == 0) {
      std::fwrite(&t, sizeof(double), 1, fr);
      for (int i = 0; i < NP; i++) std::fwrite(q[i], sizeof(double), D, fr);
      for (int i = 0; i < NP; i++) std::fwrite(w[i], sizeof(double), D, fr);
      for (int r = 0; r < K; r++) std::fwrite(Y[r], sizeof(double), K, fr);
      for (int r = 0; r < K; r++) std::fwrite(Z[r], sizeof(double), NPAIR, fr);
      std::fflush(fr);
    }
  }
  std::fclose(fs);
  std::fclose(fb);
  if (fr) std::fclose(fr);
  FILE* fo = std::fopen((prefix + ".summary.txt").c_str(), "w");
  std::fprintf(fo, "scheme %d\nh %.17g\nyears %.17g\nsteps %ld\nB %.17g\nH %.17g\nkepler_fail %ld\n", scheme, h, h * (double)(nblocks * spb), nblocks * spb, Ball, Hall, kepler_fail);
  std::fprintf(fo, "Hrow"); for (int r = 0; r < K; r++) std::fprintf(fo, " %.17g", Hrow[r]); std::fprintf(fo, "\n");
  std::fprintf(fo, "state"); for (int i = 0; i < NP; i++) for (int d = 0; d < D; d++) std::fprintf(fo, " %.17g", q[i][d]);
  for (int i = 0; i < NP; i++) for (int d = 0; d < D; d++) std::fprintf(fo, " %.17g", w[i][d]);
  std::fprintf(fo, "\n");
  std::fclose(fo);
  return 0;
}
