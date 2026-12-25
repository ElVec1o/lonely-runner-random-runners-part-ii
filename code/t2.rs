// t2.rs -- part A (I_n by two independent Monte Carlo formulas), part B (exact partial sums Lambda_1).
use std::f64::consts::PI;
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0; z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
    fn f(&mut self) -> f64 { ((self.next() >> 11) as f64 + 0.5) / 9007199254740992.0 }
}
fn fact(n: usize) -> f64 { (1..=n).map(|x| x as f64).product() }
// method 1: f(x) = int_{|y|_1<=1} delta(x.y) dy = sum_signs S(a)/(n-1)!,  S(a)= sum_i (a_i)_+^{n-2}/prod_{j!=i}(a_i-a_j)
fn f_cross(x: &[f64]) -> f64 {
    let n = x.len(); let mut tot = 0.0;
    let mut a = vec![0.0f64; n];
    for s in 0..(1usize << n) {
        for i in 0..n { a[i] = if (s >> i) & 1 == 1 { -x[i] } else { x[i] }; }
        let mut sm = 0.0;
        for i in 0..n {
            if a[i] <= 0.0 { continue; }
            let mut den = 1.0; for j in 0..n { if j != i { den *= a[i] - a[j]; } }
            sm += a[i].powi(n as i32 - 2) / den;
        }
        tot += sm;
    }
    tot / fact(n - 1)
}
// method 2: density at 0 of y.X (X uniform cube) for real y with nonzero entries
fn f_cube(y: &[f64]) -> f64 {
    let n = y.len(); let w: Vec<f64> = y.iter().map(|v| v.abs()).collect();
    let c: f64 = y.iter().filter(|v| **v < 0.0).map(|v| -v).sum();
    let tot: f64 = w.iter().sum();
    if c <= 0.0 || c >= tot { return 0.0; }
    let mut sm = 0.0;
    for e in 0..(1usize << n) {
        let mut s = c; let mut par = 1.0;
        for i in 0..n { if (e >> i) & 1 == 1 { s -= w[i]; par = -par; } }
        if s > 0.0 { sm += par * s.powi(n as i32 - 1); }
    }
    sm / (fact(n - 1) * w.iter().product::<f64>())
}
fn zeta(n: usize) -> f64 { let mut s = 0.0; for k in 1..2000000u64 { s += (k as f64).powi(-(n as i32)); } s + (2000000f64).powi(1 - n as i32) / (n as f64 - 1.0) }
struct Acc { n: u64, m: f64, s2: f64 }
impl Acc { fn new() -> Acc { Acc { n: 0, m: 0.0, s2: 0.0 } }
    fn add(&mut self, x: f64) { self.n += 1; let d = x - self.m; self.m += d / self.n as f64; self.s2 += d * (x - self.m); }
    fn se(&self) -> f64 { (self.s2 / (self.n as f64 - 1.0) / self.n as f64).sqrt() } }
fn job_i() {
    let npts: u64 = 10_000_000;
    println!("PART A: I_n by Monte Carlo, {} points per method per n", npts);
    println!("n\tmethod\tI_n\tse\tsuspect_pts\tc_n=I_n/(2(2^n-1)zeta(n))\tse_c");
    for n in 2..=5usize {
        let zn = zeta(n); let kfac = 2.0 * ((1u64 << n) as f64 - 1.0) * zn;
        // method 1
        let mut rng = Rng(1000 + n as u64); let mut acc = Acc::new(); let mut sus = 0u64; let mut x = vec![0.0; n];
        for _ in 0..npts { for i in 0..n { x[i] = rng.f(); } let v = f_cross(&x); if !v.is_finite() || v < -1e-9 { sus += 1; continue; } acc.add(v); }
        println!("{}\tcross(x in cube)\t{:.6}\t{:.6}\t{}\t{:.6}\t{:.6}", n, acc.m, acc.se(), sus, acc.m / kfac, acc.se() / kfac);
        let (i1, s1) = (acc.m, acc.se());
        // method 2: y uniform in B_1, I_n = vol(B1) E f_cube(y)
        let vol = (1u64 << n) as f64 / fact(n);
        let mut rng = Rng(2000 + n as u64); let mut acc = Acc::new(); let mut sus = 0u64; let mut y = vec![0.0; n];
        for _ in 0..npts {
            let mut e = vec![0.0; n + 1]; let mut t = 0.0; for i in 0..=n { e[i] = -rng.f().ln(); t += e[i]; }
            for i in 0..n { let m = e[i] / t; y[i] = if rng.next() & 1 == 1 { -m } else { m }; }
            let l1: f64 = y.iter().map(|v| v.abs()).sum();
            let v = f_cube(&y); if !v.is_finite() || v < -1e-9 || v > n as f64 / l1 * 1.0001 { sus += 1; continue; } acc.add(vol * v);
        }
        println!("{}\tcube(y in B1)\t{:.6}\t{:.6}\t{}\t{:.6}\t{:.6}", n, acc.m, acc.se(), sus, acc.m / kfac, acc.se() / kfac);
        let diff = (i1 - acc.m).abs() / (s1 * s1 + acc.se() * acc.se()).sqrt();
        println!("{}\tagreement of methods: |diff|/combined se = {:.2}", n, diff);
        if n == 2 { println!("2\tcontrol: 4 ln 2 = {:.6}, c_2 = 4 ln2/pi^2 = {:.6}", 4.0 * 2f64.ln(), 4.0 * 2f64.ln() / (PI * PI)); }
    }
}
fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
// exact numerator of the cube density at 0 for integer k, entries nonzero m of them; returns density as f64 (numerator exact i128)
fn f_k(k: &[i64]) -> f64 {
    let w: Vec<i128> = k.iter().filter(|v| **v != 0).map(|v| v.abs() as i128).collect();
    let c: i128 = k.iter().filter(|v| **v < 0).map(|v| (-*v) as i128).sum();
    let tot: i128 = w.iter().sum(); let m = w.len();
    if c == 0 || c == tot { return 0.0; }
    let mut num: i128 = 0;
    for e in 0..(1usize << m) {
        let mut s = c; let mut par = 1i128;
        for i in 0..m { if (e >> i) & 1 == 1 { s -= w[i]; par = -par; } }
        if s > 0 { num += par * s.pow(m as u32 - 1); }
    }
    let den: i128 = (1..m as i128).product::<i128>() * w.iter().product::<i128>();
    num as f64 / den as f64
}
fn rec(pos: usize, n: usize, budget: i64, k: &mut Vec<i64>, started: bool, rmax: i64, out: &mut f64, cnt: &mut u64) {
    if pos == n {
        let l1: i64 = k.iter().map(|v| v.abs()).sum();
        if l1 < 3 || l1 % 2 == 0 || l1 >= rmax { return; }
        let g = k.iter().fold(0, |a, &b| gcd(a, b)); if g != 1 { return; }
        *cnt += 1; *out += f_k(k); return;
    }
    let lo = if started { -budget } else { 0 };
    for v in lo..=budget { k[pos] = v; rec(pos + 1, n, budget - v.abs(), k, started || v != 0, rmax, out, cnt); }
    k[pos] = 0;
}
fn lam1(n: usize, rmax: i64) -> (f64, u64) { // sum over primitive k mod +-, |k|_1 odd, 3 <= |k|_1 < rmax
    let mut k = vec![0i64; n]; let mut out = 0.0; let mut cnt = 0u64;
    rec(0, n, rmax - 1, &mut k, false, rmax, &mut out, &mut cnt); (out, cnt)
}
fn job_b(cn: &[f64; 6]) {
    println!("PART B: Lambda_1(n,1/2-s) exact (integer numerators), s = 1/(2R), |k|_1 < R");
    println!("n\ts\tR\t#k\tLambda_1\tLambda_1*s^(n-1)\tc_n(used)\trel.dev (L1 s^(n-1) / c_n - 1)");
    let list: Vec<(usize, Vec<i64>)> = vec![(2, vec![10, 25, 50, 100, 200, 500, 1000]), (3, vec![10, 25, 50, 100, 200]), (4, vec![10, 25, 50, 100])];
    for (n, rs) in list { for r in rs {
        let s = 1.0 / (2.0 * r as f64); let (l, c) = lam1(n, r);
        let v = l * s.powi(n as i32 - 1);
        println!("{}\t{}\t{}\t{}\t{:.6}\t{:.6}\t{:.6}\t{:+.3}", n, s, r, c, l, v, cn[n], v / cn[n] - 1.0);
    } }
}

// formula-free third check: I_n = vol(B1) * E[delta(x.y)], delta approximated by 1{|x.y|<eps}/(2 eps), x uniform cube, y uniform B1
fn job_chk() {
    println!("CHK: formula-free window estimator of I_n, 2e8 pairs per (n,eps)");
    println!("n\teps\tI_n\tse\thits");
    for n in 2..=5usize { for &eps in &[0.01f64, 0.005] {
        let mut rng = Rng(5000 + n as u64 + (eps * 1e4) as u64); let npairs: u64 = 200_000_000;
        let vol = (1u64 << n) as f64 / fact(n); let mut hits = 0u64;
        let mut x = vec![0.0; n]; let mut e = vec![0.0; n + 1];
        for _ in 0..npairs {
            let mut t = 0.0; for i in 0..=n { e[i] = -rng.f().ln(); t += e[i]; }
            let mut dot = 0.0;
            for i in 0..n { x[i] = rng.f(); let m = e[i] / t; dot += x[i] * if rng.next() & 1 == 1 { -m } else { m }; }
            if dot.abs() < eps { hits += 1; }
        }
        let p = hits as f64 / npairs as f64; let est = vol * p / (2.0 * eps); let se = vol * (p * (1.0 - p) / npairs as f64).sqrt() / (2.0 * eps);
        println!("{}\t{}\t{:.6}\t{:.6}\t{}", n, eps, est, se, hits);
    } }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("i") => job_i(), Some("chk") => job_chk(),
        Some("b") => { // c_n from args: c2 c3 c4 c5 (values from part A)
            let mut cn = [0.0; 6]; for n in 2..=4 { cn[n] = a[n].parse().unwrap(); } job_b(&cn) }
        _ => eprintln!("usage: t2 i | t2 b c2 c3 c4"),
    }
}
