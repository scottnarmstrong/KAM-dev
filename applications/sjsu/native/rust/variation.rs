// Copyright (c) 2026. Released under Apache 2.0.
// Experimental proposer. No Rust code is loaded into the Lean process.
//
// A scalar coefficient has at most 100 magnitude bits. Each dot product
// has at most 6*47 terms. Accumulate ab as a0*b0 + 2^64*(a1*b0+b1*a0)
// + 2^128*a1*b1, with signed upper halves and unsigned lower halves.
const LIMIT: i128 = 1 << 100;
const MAX: usize = 47;

#[derive(Clone, Copy, Default)]
struct Acc {
    lo: u128,
    cross: i128,
    hi: i128,
}

#[inline(always)]
fn parts(a: i128) -> (u64, i64) {
    (a as u64, (a >> 64) as i64)
}

#[inline(always)]
fn wide(a: u128, b: u128) -> (u128, u128) {
    let (a0, a1) = (a as u64 as u128, a >> 64);
    let (b0, b1) = (b as u64 as u128, b >> 64);
    let p0 = a0*b0;
    let p1 = a0*b1 + (p0 >> 64);
    let p2 = a1*b0 + (p1 as u64 as u128);
    ((p2 << 64) | p0 as u64 as u128, a1*b1 + (p1 >> 64) + (p2 >> 64))
}

impl Acc {
    #[inline(always)]
    fn add(&mut self, a: (u64, i64), b: (u64, i64)) {
        let v = (a.0 as u128) * (b.0 as u128);
        let (lo, carry) = self.lo.overflowing_add(v);
        self.lo = lo;
        self.cross += (a.1 as i128)*(b.0 as i128) + (b.1 as i128)*(a.0 as i128);
        self.hi += (a.1 as i128)*(b.1 as i128) + carry as i128;
    }

    // Extract floor(t * gain / 2^206). Only bits 206 through 333 are
    // needed. The sign of t supplies the upper sign-extension term.
    #[inline(always)]
    fn reduce(self, gain: u128) -> i128 {
        let mid = self.cross + (self.lo >> 64) as i128;
        let lo = ((mid as u128) << 64) | self.lo as u64 as u128;
        let hi = self.hi + (mid >> 64);
        let (_, carry) = wide(lo, gain);
        let (p, q) = wide(hi as u128, gain);
        let (p, c) = p.overflowing_add(carry);
        let q = q.wrapping_add(c as u128).wrapping_sub((hi >> 127) as u128 & gain);
        ((p >> 78) | (q << 50)) as i128
    }
}

fn fit(a: i128) -> bool {
    (-LIMIT < a) && (a < LIMIT)
}

// Arguments are 16-byte aligned, non-overlapping arrays supplied by
// the C caller. It converts the GMP inputs and allocates all outputs.
#[no_mangle]
pub extern "C" fn rust_variation(
    m: usize,
    jac: &[i128; 36*MAX],
    f: &mut [i128; 144],
    y: &mut [i128; 72*(MAX+2)],
) -> i32 {
    if !(1..=MAX).contains(&m) || !jac[..36*m].iter().all(|&a| fit(a)) ||
        !f.iter().all(|&a| fit(a)) {
        return 0;
    }
    y[..144].copy_from_slice(f);
    for n in 0..m {
        let gain = (1u128 << 110) / ((n+1)*(n+2)) as u128;
        for i in 0..6 {
            let mut s = [Acc::default(); 12];
            for k in 0..=n {
                let b = &y[72*(n-k)..72*(n-k+1)];
                for (r, row) in b.chunks_exact(12).enumerate() {
                    let a = parts(jac[36*k+6*i+r]);
                    for j in 0..12 {
                        s[j].add(a, parts(row[j]));
                    }
                }
            }
            for j in 0..12 {
                let a = s[j].reduce(gain);
                if !fit(a) { return 0; }
                y[72*(n+2)+12*i+j] = a;
            }
        }
    }
    for i in 0..72 {
        let mut u = 0i128;
        let mut v = 0i128;
        for k in (1..=m+1).rev() {
            let a = y[72*k+i];
            u = (u >> 2) + a;
            v = (v >> 2) + (k as i128)*a;
        }
        f[i] = y[i] + (u >> 2);
        f[72+i] = v;
    }
    1
}
