/*
 * Copyright (c) 2026. Released under Apache 2.0.
 * Quadratic proposals for the planar SJSU system. Standalone process.
 * Reads the first-order stream and the left second variation. Emits a
 * separate polynomial stream and the right second variation. Lean tests
 * the complete data independently, including both endpoint conditions.
 * In --maps mode emit the affine response of the chart over the block.
 * These maps are only for choosing starting values. Lean never reads them.
 */
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Z = mpz_class;
using Row = std::array<Z, 6>;
using Pair = std::array<Z, 2>;
using Matrix = std::array<Row, 6>;
using Edges = std::array<Pair, 6>;
using Form = std::array<Z, 3>;
using Chart = std::array<std::array<Z, 78>, 12>;
using Series = std::vector<Z>;

constexpr int first[] = {0, 1, 2, 0, 0, 1};
constexpr int other[] = {3, 3, 3, 1, 2, 2};
const Z mass[] = {Z("1395421454359699355236462166807131316178308733"),
                  Z("417750932494184055510557333919189086653117777"),
                  Z("63812728183446124399693176727058357456362995")};
constexpr int high = 896;
constexpr int low = 512;

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

int digit(std::istream& in) {
    int a = in.get();
    require(33 <= a && a <= 96, "invalid or missing digit");
    return a - 33;
}

Z readInt(std::istream& in, int n) {
    unsigned char a[30];
    for (int k = 0; k < n; ++k) a[k] = digit(in);
    Z x;
    mpz_import(x.get_mpz_t(), n, -1, 1, 0, 2, a);
    return x - (Z(1) << (6*n - 1));
}

void writeInt(std::ostream& out, const Z& x) {
    unsigned char a[20] = {};
    size_t count = 0;
    Z u = x + (Z(1) << 119);
    require(u >= 0 && mpz_sizeinbase(u.get_mpz_t(), 2) <= 120, "proposal overflow");
    mpz_export(a, &count, -1, 1, 0, 2, u.get_mpz_t());
    for (unsigned char c : a) out.put(static_cast<char>(33 + c));
}

Series read(std::istream& in, int n, int digits) {
    Series x(n);
    for (auto& v : x) v = readInt(in, digits);
    return x;
}

Z pack(const Series& a, int j, int stride, int n, int width) {
    Z r = 0;
    for (int i = n - 1; i >= 0; --i) {
        r <<= width;
        r += a.at(j + stride*i);
    }
    return r;
}

Z head(const Z& x, int w) {
    Z y;
    mpz_fdiv_r_2exp(y.get_mpz_t(), x.get_mpz_t(), w);
    if (mpz_tstbit(y.get_mpz_t(), w - 1)) y -= Z(1) << w;
    return y;
}

Z pop(Z& x) {
    Z y = head(x, low);
    x -= y;
    x >>= low;
    return y;
}

// Formal division by a series with positive constant term. Round each
// coefficient towards minus infinity. The first unfilled lane is dropped.
Series divide(Z p, const Z& q, int n) {
    const Z d = head(q, high);
    require(d > 0, "nonpositive denominator");
    Series result(n);
    for (auto& v : result) {
        Z x = head(p, high);
        mpz_fdiv_q(v.get_mpz_t(), x.get_mpz_t(), d.get_mpz_t());
        p -= q*v;
        p -= head(p, high);
        p >>= high;
    }
    return result;
}

Edges relative(const Row& u) {
    Edges out;
    for (int l = 0; l < 6; ++l) {
        for (int k = 0; k < 2; ++k) {
            out[l][k] = u[2*first[l]+k];
            if (other[l] != 3) out[l][k] -= u[2*other[l]+k];
        }
    }
    return out;
}

// Direct solar terms, the acceleration of the Sun and mutual terms.
Row assemble(const Edges& f) {
    Row r;
    for (int k = 0; k < 2; ++k) {
        Z g = 0;
        for (int j = 0; j < 3; ++j) g -= mass[j]*f[j][k];
        for (int i = 0; i < 3; ++i) r[2*i+k] = g - (f[i][k] << 160);
        for (int l = 3; l < 6; ++l) {
            int i = first[l], j = other[l];
            r[2*i+k] -= mass[j]*f[l][k];
            r[2*j+k] += mass[i]*f[l][k];
        }
    }
    return r;
}
// At scale 2^96, propose the four half-Hessian components for each edge.
std::array<std::array<Z,4>,6> factors(const Series& x, const Series& w, int p,
                                      int m, int n, std::ostream* out) {
    std::array<std::array<Z,4>,6> t;
    Row r;
    for (int k = 0; k < 6; ++k) r[k] = pack(x, k, 6, std::min(p+2,m), high);
    Edges e = relative(r);
    for (int l = 0; l < 6; ++l) {
        const Pair& v = e[l];
        Z square[2] = {v[0]*v[0],v[1]*v[1]};
        Z s = square[0]+square[1];
        Z den = 2*s*s;
        Z gain = pack(w,l,6,std::min(p,m),high) << 96;
        for (int i = 0; i < 2; ++i) {
            for (int j = 0; j < 2; ++j) {
                Z target = (15*square[i] - (i == j ? 9 : 3)*s)*v[j]*gain;
                Series a = divide(target,den,m);
                if (out) for (const Z& u : a) writeInt(*out,u);
                t[l][2*i+j] = pack(a,0,1,std::min(m,n),low);
            }
        }
    }
    return t;
}

std::vector<Matrix> tangent(const Series& j, int m, int n) {
    std::vector<Matrix> a(n);
    std::array<Form,6> edge;
    for (int l = 0; l < 6; ++l) {
        for (int k = 0; k < 3; ++k) {
            edge[l][k] = pack(j,(3*l+k)*m,1,std::min(n,m),low);
        }
    }
    for (int col = 0; col < 6; ++col) {
        Row r;
        r[col] = 1;
        Edges e = relative(r), u;
        for (int l = 0; l < 6; ++l) {
            for (int k = 0; k < 2; ++k) {
                u[l][k] = edge[l][k]*e[l][0] + edge[l][k+1]*e[l][1];
            }
        }
        Row v = assemble(u);
        for (auto& mtx : a) {
            for (int k = 0; k < 6; ++k) mtx[k][col] = pop(v[k]);
        }
    }
    return a;
}

// Normal replay uses 96 fractional bits for the chart. The independent
// linear and inhomogeneous maps use 64 extra bits during preparation.
void advance(Chart& c, int q, Row source, const std::vector<Matrix>& a, std::ostream* out) {
    const int n = static_cast<int>(a.size());
    std::vector<Row> z(n+2);
    for (int i = 0; i < 6; ++i) {
        z[0][i] = c[i][q];
        z[1][i] = c[6+i][q];
    }
    for (int s = 0; s < n; ++s) {
        for (int i = 0; i < 6; ++i) {
            Z u = 0;
            for (int k = 0; k <= s; ++k) {
                for (int j = 0; j < 6; ++j) {
                    mpz_addmul(u.get_mpz_t(),a[k][i][j].get_mpz_t(),z[s-k][j].get_mpz_t());
                }
            }
            u <<= 96;
            Z forcing = pop(source[i]);
            if (!out) forcing <<= 64;
            u += forcing;
            u >>= 352;
            mpz_fdiv_q_ui(z[s+2][i].get_mpz_t(),u.get_mpz_t(),(s+1)*(s+2));
        }
    }
    for (int k = 0; k < 6; ++k) {
        if (out) for (const auto& row : z) writeInt(*out,row[k]);
        Z x = 0, v = 0;
        for (int s = n+1; s > 0; --s) {
            x = (x >> 2) + z[s][k];
            v = (v >> 2) + s*z[s][k];
        }
        c[k][q] = (x >> 2) + z[0][k];
        c[6+k][q] = v;
    }
}

void step(std::istream& in, std::ostream* out, Chart& c, int len, int n,
          Chart* linear = nullptr) {
    int p = digit(in), m = digit(in);
    require(m > 0 && m <= 47 && m <= p && p <= 79,"invalid base orders");
    Series x = read(in,6*(p+2),30);
    read(in,6*p,30);
    Series w = read(in,6*p,30);
    read(in,12,30);
    Series j = read(in,18*m,20);
    Series y = read(in,72*(m+2),20);
    read(in,144,20);
    if (out) {
        out->put(static_cast<char>(33+len));
        out->put(static_cast<char>(33+n+2));
    }
    const auto t = factors(x,w,p,len,n,out);
    const auto a = tangent(j,m,n);
    std::array<Edges,12> h;
    for (int i = 0; i < 12; ++i) {
        Row r;
        for (int k = 0; k < 6; ++k) r[k] = pack(y,12*k+i,72,std::min(n,m+2),low);
        h[i] = relative(r);
    }
    int q = 0;
    for (int i = 0; i < 12; ++i) {
        std::array<Form,6> matrix;
        for (int l = 0; l < 6; ++l) {
            for (int k = 0; k < 3; ++k) {
                matrix[l][k] = t[l][k]*h[i][l][0] + t[l][k+1]*h[i][l][1];
            }
        }
        for (int b = i; b < 12; ++b) {
            Edges f;
            for (int l = 0; l < 6; ++l) {
                for (int k = 0; k < 2; ++k) {
                    f[l][k] = matrix[l][k]*h[b][l][0] + matrix[l][k+1]*h[b][l][1];
                }
            }
            advance(c,q++,assemble(f),a,out);
        }
    }
    if (linear) {
        for (int j = 0; j < 12; ++j) advance(*linear,j,Row{},a,nullptr);
    }
    if (out) require(out->good(),"write failure");
}

int parse(const char* x, int cap) {
    char* end = nullptr;
    long n = std::strtol(x,&end,10);
    require(*end == 0 && n > 0 && n <= cap,"bad order or count");
    return static_cast<int>(n);
}
// Signed little-endian 192-bit words at scale 2^160.
void writeMapEntry(std::ostream& out, const Z& x) {
    unsigned char data[24] = {};
    static const Z limit = Z(1) << 191;
    require(-limit <= x && x < limit,"transfer overflow");
    Z residue;
    mpz_fdiv_r_2exp(residue.get_mpz_t(),x.get_mpz_t(),192);
    size_t count = 0;
    mpz_export(data,&count,-1,1,0,0,residue.get_mpz_t());
    out.write(reinterpret_cast<const char*>(data),sizeof(data));
}

void maps(const char* base, const char* file, int samples, int count, int m, int n) {
    require(count % samples == 0,"sampling stride must divide length");
    std::ifstream in(base,std::ios::binary);
    std::ofstream out(file,std::ios::binary);
    require(in && out,"transfer files");
    Chart linear{}, shift{};
    for (int i = 0; i < 12; ++i) linear[i][i] = Z(1) << 160;
    for (int k = 1; k <= count; ++k) {
        step(in,nullptr,shift,m,n,&linear);
        if (k % samples != 0) continue;
        for (int i = 0; i < 12; ++i) {
            for (int j = 0; j < 12; ++j) writeMapEntry(out,linear[i][j]);
            for (const auto& v : shift[i]) writeMapEntry(out,v);
        }
        require(out.good(),"map write failure");
    }
    require(in.peek() == EOF && in.eof(),"invalid base length");
    out.close();
    require(!out.fail(),"failed to close map file");
}
} // namespace

int main(int argc, char** argv) {
    try {
        require(argc == 8,"usage: bend BASE LEFT EXTRA RIGHT STEPS T_TERMS Z_ACCEL_TERMS"
                           " or bend --maps BASE OUTPUT STRIDE STEPS T_TERMS Z_ACCEL_TERMS");
        int count = parse(argv[5],10000);
        int m = parse(argv[6],47);
        int n = parse(argv[7],47);
        if (std::string(argv[1]) == "--maps") {
            maps(argv[2],argv[3],parse(argv[4],10000),count,m,n);
            return 0;
        }
        std::ifstream a(argv[1],std::ios::binary), b(argv[2],std::ios::binary);
        require(a && b,"input files");
        Chart c;
        for (auto& row : c) {
            for (auto& x : row) x = readInt(b,20);
        }
        require(b.peek() == EOF && b.eof(),"invalid left data");
        std::ofstream out(argv[3],std::ios::binary);
        require(out.good(),"output file");
        for (int k = 0; k < count; ++k) step(a,&out,c,m,n);
        require(a.peek() == EOF && a.eof(),"invalid base length");
        out.close();
        require(!out.fail(),"failed to close proposal file");
        std::ofstream right(argv[4],std::ios::binary);
        for (const auto& row : c) {
            for (const auto& x : row) writeInt(right,x);
        }
        right.close();
        require(!right.fail(),"failed to write endpoint");
        return 0;
    } catch (const std::exception& e) {
        std::fprintf(stderr,"bend: %s\n",e.what());
        return 1;
    }
}
