// t1.rs -- Theorem 3S finite check (part A) and plane lemma P3 (part B). Exact integer arithmetic.
include!("mlcore.rs");
use std::collections::BTreeMap;
fn g2(a: u64, b: u64) -> u64 { gcd(a as U, b as U) as u64 }
fn lt(r: (U, U), n: U, d: U) -> bool { r.0 * d < n * r.1 }   // r < n/d
fn le(r: (U, U), n: U, d: U) -> bool { r.0 * d <= n * r.1 }
/// Theorem-3S predicted ML as Option<(num,den)> for a triple a<b<c, None if not predicted below 1/3.
fn predicted(a: u64, b: u64, c: u64) -> Vec<(U, U)> {
    let mut out = vec![];
    if c == a + b && a % 3 != b % 3 {
        let p1 = 2 * a + b; let p2 = a + 2 * b;
        let p = if p1 % 3 == 1 { p1 } else { assert!(p2 % 3 == 1); p2 };
        out.push(((p - 1) as U, (3 * p) as U));            // 1/3 - 1/(3P) = (P-1)/(3P)
    }
    if a == 1 && b == 2 && c % 3 == 0 { let s = c / 3; out.push((s as U, (3 * s + 1) as U)); }
    out
}
fn red(r: (U, U)) -> (U, U) { let g = gcd(r.0, r.1).max(1); (r.0 / g, r.1 / g) }

/// u64 incremental twin of ml() (same candidate set, every numerator); cross-checked against ml() in main
fn ml_fast(v: &[u64]) -> (U, U) {
    let (mut bn, mut bd): (u64, u64) = (0, 1);
    let mut ls: Vec<u64> = Vec::new();
    for i in 0..v.len() { for j in i..v.len() { ls.push(v[i] + v[j]); } }
    ls.sort(); ls.dedup();
    let mut r = vec![0u64; v.len()]; let mut step = vec![0u64; v.len()];
    for &l in &ls {
        for i in 0..v.len() { r[i] = 0; step[i] = v[i] % l; }
        for k in 0..l {
            let mut m = l; let mut cut = false;
            for i in 0..v.len() { let x = r[i]; let d = if x < l - x { x } else { l - x }; if d < m { m = d; if m * bd <= bn * l { cut = true; break; } } }
            if !cut && m * bd > bn * l { bn = m; bd = l; }
            for i in 0..v.len() { let mut y = r[i] + step[i]; if y >= l { y -= l; } r[i] = y; }
        }
    }
    red((bn as U, bd as U))
}
fn job_a() {
    let nmax = 120u64;
    let (mut tot, mut below, mut spor, mut notpred, mut valmis, mut pred_notbelow) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let (mut c25le, mut c25lt, mut c25le_spor, mut c25lt_spor) = (0u64, 0u64, 0u64, 0u64);
    let mut act: BTreeMap<(U, U), u64> = BTreeMap::new();
    let mut prd: BTreeMap<(U, U), u64> = BTreeMap::new();
    let mut ex_spor: Vec<(u64, u64, u64)> = vec![]; let mut ex25: Vec<((u64, u64, u64), (U, U))> = vec![];
    for a in 1..=nmax { for b in a + 1..=nmax { for c in b + 1..=nmax {
        if g2(g2(a, b), c) != 1 { continue; }
        tot += 1;
        let r = red(ml(&[a, b, c]).0);
        let rel = c == a + b || b == 2 * a || c == 2 * a || c == 2 * b;
        let pv = predicted(a, b, c);
        let is_below = lt(r, 1, 3);
        if is_below {
            below += 1; *act.entry(r).or_insert(0) += 1;
            if !rel { spor += 1; if ex_spor.len() < 10 { ex_spor.push((a, b, c)); } }
            if pv.is_empty() { notpred += 1; }
        }
        if !pv.is_empty() {
            *prd.entry(red(pv[0])).or_insert(0) += 1;
            for p in &pv { if red(*p) != r { valmis += 1; println!("VALUE MISMATCH {:?} ml={:?} pred={:?}", (a, b, c), r, p); } }
            if !is_below { pred_notbelow += 1; }
        }
        if le(r, 2, 5) { c25le += 1; if !rel { c25le_spor += 1; if ex25.len() < 8 { ex25.push(((a, b, c), r)); } } }
        if lt(r, 2, 5) { c25lt += 1; if !rel { c25lt_spor += 1; } }
    } } }
    println!("PART A: primitive triples 1<=a<b<c<={}: {}", nmax, tot);
    println!("ML<1/3 triples: {}", below);
    println!("SPORADIC (ML<1/3, none of c=a+b,b=2a,c=2a,c=2b): {}   [prediction 0]  examples {:?}", spor, ex_spor);
    println!("ML<1/3 but not in Theorem-3S family: {}  [prediction 0]", notpred);
    println!("Theorem-3S family member with ML != formula (Lemma D1 value): {}  [prediction 0]", valmis);
    println!("Theorem-3S family member with ML >= 1/3: {}  [prediction 0]", pred_notbelow);
    let mut mism_tab = 0;
    println!("s\tvalue s/(3s+1)\tactual_count(ML = s/(3s+1))\tformula_count(family members with that value)\tmatch");
    for s in 1..=12u128 {
        let key = red((s, 3 * s + 1));
        let a = *act.get(&key).unwrap_or(&0); let p = *prd.get(&key).unwrap_or(&0);
        if a != p { mism_tab += 1; }
        println!("{}\t{}/{}\t{}\t{}\t{}", s, key.0, key.1, a, p, a == p);
    }
    // all values below 1/3: actual vs predicted maps identical?
    let same_maps = act == prd;
    println!("full value distribution below 1/3 (actual vs formula) identical: {} ({} distinct values)", same_maps, act.len());
    println!("per-s mismatches: {}", mism_tab);
    println!("NEG CONTROL threshold 2/5: ML<=2/5 triples {} (SPORADIC {}) ; ML<2/5 triples {} (SPORADIC {})  [must be positive]", c25le, c25le_spor, c25lt, c25lt_spor);
    println!("  examples of sporadic at <=2/5: {:?}", ex25);
    let (r, _) = ml(&[1, 4, 6]); println!("  control {{1,4,6}} ML = {}/{} (expected 2/5)", red(r).0, red(r).1);
}
// reduced basis of k^perp cap Z^3 (k primitive): column ops to make k -> (+-1,0,0)
fn kernel_basis(k: [i64; 3]) -> [[i64; 3]; 2] {
    let mut kv = k; let mut m = [[1i64, 0, 0], [0, 1, 0], [0, 0, 1]]; // m[i] = column i (vector in Z^3)
    loop {
        let nz: Vec<usize> = (0..3).filter(|&i| kv[i] != 0).collect();
        if nz.len() <= 1 { break; }
        let (mut i, mut j) = (nz[0], nz[1]);
        if kv[i].abs() < kv[j].abs() { std::mem::swap(&mut i, &mut j); }  // |kv[i]| >= |kv[j]|
        let q = kv[i] / kv[j];
        kv[i] -= q * kv[j]; for t in 0..3 { m[i][t] -= q * m[j][t]; }
    }
    let idx: Vec<usize> = (0..3).filter(|&i| kv[i] == 0).collect();
    let mut b = [m[idx[0]], m[idx[1]]];
    // Lagrange-Gauss
    let dot = |x: &[i64; 3], y: &[i64; 3]| x[0] * y[0] + x[1] * y[1] + x[2] * y[2];
    loop {
        if dot(&b[0], &b[0]) > dot(&b[1], &b[1]) { b.swap(0, 1); }
        let (d, nn) = (dot(&b[0], &b[1]), dot(&b[0], &b[0]));
        if 2 * d.abs() <= nn { break; }
        let q = (2 * d + nn).div_euclid(2 * nn);
        for t in 0..3 { b[1][t] -= q * b[0][t]; }
    }
    for bb in &b { assert!(dot(bb, &k) == 0); }
    b
}
fn job_b() {
    let mut rng = Rng(0xD1B54A32D192ED03);
    { let mut r2 = Rng(777); let mut bad = 0; for _ in 0..3000 { let mut v = vec![]; while v.len() < 3 { v.push(1 + r2.next() % 400); } if ml_fast(&v) != red(ml(&v).0) { bad += 1; } }
      println!("ml_fast vs ml_standard on 3000 random triples (speeds<=400): {} mismatches", bad); if bad > 0 { std::process::exit(1); } }
    let nk = 2000usize; let nu = 50usize;
    let (mut ntest, mut nbelow, mut viol, mut viol_c, mut viol_nz, mut ntest_nz) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let mut maxratio = 0f64; let mut maxratio_arg = String::new(); let mut short = 0;
    let mut nk_done = 0; let mut nk_nz = 0;
    while nk_done < nk {
        let mut k = [0i64; 3];
        for t in 0..3 { k[t] = (rng.next() % 61) as i64 - 30; }
        let l1: i64 = k.iter().map(|x| x.abs()).sum();
        if l1 < 4 || l1 > 30 { continue; }
        if !(k.iter().any(|&x| x > 0) && k.iter().any(|&x| x < 0)) { continue; }
        if gcd(gcd(k[0].unsigned_abs() as U, k[1].unsigned_abs() as U), k[2].unsigned_abs() as U) != 1 { continue; }
        nk_done += 1; if nk_done % 200 == 0 { println!("progress {} k done", nk_done); } let nzk = k.iter().all(|&x| x != 0); if nzk { nk_nz += 1; }
        let kinf = k.iter().map(|x| x.abs()).max().unwrap() as U;
        let bas = kernel_basis(k);
        // Lambda = pl/ql
        let (pl, ql): (U, U) = if l1 % 2 == 0 { (1, 2) } else { ((l1 - 1) as U, (2 * l1) as U) };
        let mut got = 0; let mut tries = 0;
        while got < nu && tries < 100000 {
            tries += 1;
            let u = [(rng.next() % 121) as i64 - 60, (rng.next() % 121) as i64 - 60];
            if gcd(u[0].unsigned_abs() as U, u[1].unsigned_abs() as U) != 1 { continue; }
            let mut v = [0i64; 3]; for t in 0..3 { v[t] = u[0] * bas[0][t] + u[1] * bas[1][t]; }
            if v.iter().any(|&x| x == 0) { continue; }
            got += 1; ntest += 1; if nzk { ntest_nz += 1; }
            let sp: Vec<u64> = v.iter().map(|x| x.unsigned_abs()).collect();
            let vinf = *sp.iter().max().unwrap() as U;
            let r = ml_fast(&sp);
            // ML < Lambda ?  r.0/r.1 < pl/ql
            if !(r.0 * ql < pl * r.1) { continue; }
            nbelow += 1;
            let diff_num = pl * r.1 - r.0 * ql; let diff_den = ql * r.1;   // Lambda - ML
            // lhs = 2 vinf diff_num/diff_den ; test lhs <= kinf  <=>  2 vinf diff_num <= kinf diff_den
            let lhs_n = 2 * vinf * diff_num;
            let ratio = lhs_n as f64 / (diff_den as f64 * kinf as f64);
            if lhs_n > kinf * diff_den { viol += 1; if nzk { viol_nz += 1; } println!("VIOLATION k={:?} u={:?} v={:?} ML={}/{} Lambda={}/{}", k, u, v, r.0, r.1, pl, ql); }
            if 4 * lhs_n > kinf * diff_den { viol_c += 1; }
            if ratio > maxratio { maxratio = ratio; maxratio_arg = format!("k={:?} u={:?} v={:?} ML={}/{} Lambda={}/{}", k, u, v, r.0, r.1, pl, ql); }
        }
        if got < nu { short += 1; }
    }
    println!("PART B: {} k (of which {} have all entries nonzero), {} (k,u) tests, {} with ML<Lambda; ks with <50 admissible u: {}", nk_done, nk_nz, ntest, nbelow, short);
    println!("VIOLATIONS of |v|inf*2*(Lambda-ML) <= |k|inf: {} (all-nonzero-k subset: {} of {} tests)  [prediction 0]", viol, viol_nz, ntest_nz);
    println!("max LHS/|k|inf = {:.6}  at {}   [prediction <= 1]", maxratio, maxratio_arg);
    println!("NEG CONTROL (|k|inf replaced by |k|inf/4): violations {} of {} below-Lambda tests  [must be positive]", viol_c, nbelow);
}
fn main() {
    if !selftest() { println!("SELFTEST FAIL"); std::process::exit(1); } println!("SELFTEST PASS");
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) { Some("a") => job_a(), Some("b") => job_b(), _ => { job_a(); job_b(); } }
}
