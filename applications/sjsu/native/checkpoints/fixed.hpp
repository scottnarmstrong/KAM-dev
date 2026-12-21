/* Copyright (c) 2026. Released under Apache 2.0.
 * Integer storage for the pilot's low-order terms only. This code does
 * not check a remainder, an inverse residual or a rounding error budget.
 */
#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using u64 = std::uint64_t;
using i64 = std::int64_t;
using u128 = __uint128_t;
using Mat = __int128_t;  // 96 fractional bits
static u64 current_step = 0;

[[noreturn]] inline void die(const char* msg, int line) {
    std::fprintf(stderr, "PILOT FAILED at step %llu, line %d: %s\n",
                 (unsigned long long)current_step, line, msg);
    std::exit(1);
}
#define CHECK(t) do { if (!(t)) die(#t, __LINE__); } while (0)

// Imported constants have 160 fractional bits.
struct Real { u128 lo; i64 hi; };
inline Real make_real(i64 a, u64 b, u64 c) { return {(u128(b)<<64)|c, a}; }
inline Mat narrow(Real x) { return Mat((u128(x.hi)<<64)|(x.lo>>64)); }

inline Mat mul(Mat x, Mat y) {
    i64 a=x>>64, c=y>>64;
    u64 b=x, d=y;
    return Mat(a)*c*(Mat(1)<<32) + ((Mat(a)*d+Mat(c)*b)>>32)
           + Mat((u128(b)*d)>>96);
}
inline bool within(Mat a, int b) {
    return a >= -Mat(b)*(Mat(1)<<96) && a < Mat(b)*(Mat(1)<<96);
}
inline double to_d(Mat x) { return double(x)*0x1p-96; }
inline Mat from_d(double x) {
    CHECK(std::isfinite(x) && std::abs(x)<1.0e6);
    return Mat(x*0x1p96);
}
#include "initial.h"
