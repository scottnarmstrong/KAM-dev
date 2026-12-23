// Untrusted advice for the Lean checker, run as a separate process.
// Input words are little endian and signed. The output alphabet is ASCII.
// No third-party crates or foreign calls are used.
use std::io::{self, Read, Write, BufReader, BufWriter};

const K: usize = 54;
const N: usize = 27;
const FINE: usize = 24;
const COARSE: usize = 16;

fn get<const L:usize>(r: &mut impl Read) -> [u8;L] {
    let mut x = [0; L];
    r.read_exact(&mut x).expect("short advice");
    x
}

// The length is the number of 60-bit groups. The least significant bit
// of the two-byte prefix is the sign. Larger digits come first.
fn number(out: &mut Vec<u8>, raw: &mut [u8], negative: bool) {
    if negative {
        let mut carry=true;
        for b in raw.iter_mut() {
            let (z,c)=(!*b).overflowing_add(carry as u8);
            *b=z;
            carry=c;
        }
        assert!(!carry);
    }
    let bytes=raw.iter().rposition(|&b| b!=0).map_or(0, |i|i+1);
    let len=(8*bytes).div_ceil(60);
    assert!(len<2048);
    out.push(48+(len>>5) as u8);
    out.push(48+((len&31) as u8)*2 + negative as u8);
    let start=out.len();
    out.resize(start+len*10,48);
    let mut cur=out.len();
    let mut buf=0u32;
    let mut bits=0;
    for &byte in &raw[..bytes] {
        buf |= (byte as u32)<<bits;
        bits+=8;
        while bits>=6 {
            cur-=1;
            out[cur]+= (buf&63) as u8;
            buf>>=6;
            bits-=6;
        }
    }
    if bits!=0 { out[cur-1]+=buf as u8; }
    assert!(cur>=start);
}

// Optional, untrusted shortening. A tail c*t^k can be replaced by
// (3-k)*c*t^2 + (k-2)*c*t^3 without changing either endpoint jet.
// Limits on changes to coefficients are only heuristics. The compiled
// Lean check evaluates the resulting residual from scratch.
fn signed64(a: &[u8]) -> Option<i64> {
    let v = i64::from_le_bytes(a[..8].try_into().unwrap());
    let sign = if v < 0 { 255 } else { 0 };
    a[8..].iter().all(|&b| b == sign).then_some(v)
}

fn add_signed(a: &mut [u8], mut c: i64) {
    for b in a {
        c += i64::from(*b);
        *b = c as u8;
        c >>= 8;
    }
}

fn shorten<const L:usize,const M:usize>(coeff: &mut [[u8;L];M], jets: bool) {
    let mut budget: u64 = if jets { 1 << 23 } else { 1 << 16 };
    let mut delta = [0i64;2];
    let begin = if jets { 4 } else { 1 };
    for k in (begin..M).rev() {
        let Some(c) = signed64(&coeff[k]) else { break };
        let j = k as u64;
        let price = if jets { j*(j-1) + 2*(j-3) + 6*(j-2) } else { j };
        if c.unsigned_abs() > budget / price { break; }
        budget -= c.unsigned_abs() * price;
        if jets {
            delta[0] += (3-k as i64)*c;
            delta[1] += (k as i64-2)*c;
        }
        coeff[k] = [0;L];
    }
    if jets {
        add_signed(&mut coeff[2],delta[0]);
        add_signed(&mut coeff[3],delta[1]);
    }
}

// A word is the signed sum of the coefficients times powers of 2^(8*D).
// Extend the sign and propagate a possible borrow to the next digit.
fn pack<const L:usize, const D:usize, const M:usize>(r:&mut impl Read, out:&mut Vec<u8>, trim: bool) {
    assert!(D<=L && D*M<=2048);
    let mut z=[0u8;2048];
    let mut borrow=false;
    let mut coeff = [[0u8;L];M];
    for a in &mut coeff { r.read_exact(a).expect("short polynomial"); }
    if trim && M >= 4 { shorten(&mut coeff, M==69 || M==39); }
    for (k,a) in coeff.iter().enumerate() {
        let neg=a[D-1]>=128;
        assert!(a[D..].iter().all(|&b| b==if neg {255} else {0}),"bad signed digit");
        for j in 0..D {
            let (b,c)=a[j].overflowing_sub(borrow as u8);
            z[D*k+j]=b;
            borrow=c;
        }
        borrow |= neg;
    }
    number(out,&mut z[..D*M],borrow);
}

fn biased(out:&mut Vec<u8>, row:&[i128;K]){
    let mut x=[0u8;16*K];
    for (bytes,&v) in x.chunks_exact_mut(16).zip(row) {
        bytes.copy_from_slice(&(v^i128::MIN).to_le_bytes());
    }
    number(out,&mut x,false);
}

// Partial pivoting proposes a left inverse. The residual and the row
// sums of that inverse are checked by Lean using the proposed integers.
fn inverse(f:&[[i128;K];K]) -> Box<[[i128;K];K]> {
    let mut a=Box::new([[0.0f64;2*K];K]);
    let scale=(1u128<<96) as f64;
    for i in 0..K {
        for j in 0..K { a[i][j]=(f[i][j] as f64)/scale; }
        a[i][K+i]=1.0;
    }
    for i in 0..K {
        let mut k=i;
        for j in i+1..K { if a[j][i].abs()>a[k][i].abs() {k=j;} }
        a.swap(i,k);
        let d=a[i][i];
        assert!(d.is_finite() && d.abs()>1.0e-14);
        let inv=1.0/d;
        for v in &mut a[i][i..] { *v*=inv; }
        let pivot=a[i];
        for j in 0..K {
            if i==j {continue;}
            let gain=a[j][i];
            for t in i..2*K { a[j][t]=(-gain).mul_add(pivot[t],a[j][t]); }
        }
    }
    let mut z=Box::new([[0i128;K];K]);
    for i in 0..K {for j in 0..K {
        let v=a[i][K+j];
        assert!(v.is_finite() && v.abs()<(1u64<<29) as f64);
        z[i][j]=(v*scale).round() as i128;
    }}
    z
}

fn node(r:&mut impl Read,out:&mut Vec<u8>){
    for _ in 0..K {pack::<FINE,FINE,1>(r,out,false);}
    let mut f=Box::new([[0i128;K];K]);
    for row in f.iter_mut() {
        for v in row.iter_mut() { *v=i128::from_le_bytes(get::<16>(r)); }
        biased(out,row);
    }
    for row in inverse(&f).iter() {biased(out,row);}
}

fn main() -> io::Result<()> {
    let args:Vec<String>=std::env::args().skip(1).collect();
    let framed=args.iter().any(|a| a=="--framed");
    let trim=args.iter().any(|a| a=="--trim");
    assert!(args.iter().all(|a| a=="--framed" || a=="--trim"), "Usage: propose [--framed] [--trim]");
    let mut r=BufReader::with_capacity(2<<20,io::stdin().lock());
    let mut w=BufWriter::new(io::stdout().lock());
    assert_eq!(&get::<4>(&mut r),b"SS9P");
    let start=u64::from_le_bytes(get::<8>(&mut r));
    let mut units=0u64;
    let mut count=0usize;
    let mut out=Vec::with_capacity(2<<20);
    node(&mut r,&mut out);
    if framed {
        w.write_all(b"SS9H")?;
        w.write_all(&start.to_le_bytes())?;
        w.write_all(&u32::try_from(out.len()).unwrap().to_le_bytes())?;
        w.write_all(&out)?;
        out.clear();
    }
    loop {
        let tag=get::<1>(&mut r)[0];
        if tag==0 {break;}
        assert!(tag==1 || tag==2);
        units+=u64::from(tag);
        count+=1;
        out.push(48+tag);
        for _ in 0..N {pack::<FINE,22,69>(&mut r,&mut out,trim);}
        for _ in 0..K*N {pack::<COARSE,14,39>(&mut r,&mut out,trim);}
        for _ in 0..45 {pack::<FINE,22,67>(&mut r,&mut out,trim);}
        for _ in 0..45*6 {pack::<COARSE,14,37>(&mut r,&mut out,trim);}
        let boundary=out.len();
        node(&mut r,&mut out);
        if framed {
            w.write_all(&u32::try_from(boundary).unwrap().to_le_bytes())?;
            w.write_all(&u32::try_from(out.len()-boundary).unwrap().to_le_bytes())?;
        }
        w.write_all(&out)?;
        out.clear();
    }
    let end=u64::from_le_bytes(get::<8>(&mut r));
    assert_eq!(2*(end-start),units);
    assert_eq!(r.read(&mut [0u8])?,0);
    if framed {
        w.write_all(&0u32.to_le_bytes())?;
        w.write_all(&end.to_le_bytes())?;
        w.write_all(&u64::try_from(count).unwrap().to_le_bytes())?;
    }
    w.flush()?;
    eprintln!("start {} end {} steps {} half_ticks {}",start,end,count,units);
    Ok(())
}
