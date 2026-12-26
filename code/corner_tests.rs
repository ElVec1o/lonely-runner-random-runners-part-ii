// corner_tests.rs -- exact ML routine (as in mlcore.rs) and the tests of Sections 'Corner laws' and 'Four speeds' of Part II.
// ML(v) = max_{t in R/Z} min_i ||v_i t||, exact rational, integer arithmetic only.
//
// Candidate set (every numerator k is kept; completeness: a local maximum joins an increasing and a decreasing piece):
//     t = k / L,   L in { v_i + v_j : 1 <= i <= j <= m },   k = 0, 1, ..., L-1   (EVERY numerator),
// i = j gives L = 2 v_i (peaks of a single tent, and t = 1/2 when L = 2).
// Differences |v_i - v_j| are not needed (a local maximum joins an increasing and a decreasing piece).
// NEVER filter k by gcd(k, L) = 1: the reduced denominator of a maximiser (e.g. 9 for (3,4,7,11), t = 1/9)
// need not be a sum of two speeds.
//
// Build:  rustc -O -C overflow-checks=on ml_standard.rs -o ml_standard
// Usage:  corner_tests selftest                      control battery, exit code 1 on any failure
//         (inherited from the standalone routine: ml V1 [V2 ...]                each V = comma separated speeds; prints ML=a/b and a maximiser
//         recheck PAIRS.tsv             lines: vector TAB claimed(a/b) TAB location TAB count
type U = u128;
fn gcd(a: U, b: U) -> U { let (mut a, mut b) = (a, b); while b != 0 { let t = a % b; a = b; b = t; } a }
/// Exact ML as a reduced fraction (num, den) together with one maximiser t = k/L (not reduced).
fn ml(v: &[u64]) -> ((U, U), (U, U)) {
    assert!(!v.is_empty() && v.iter().all(|&x| x > 0), "speeds must be positive integers");
    let (mut bn, mut bd): (U, U) = (0, 1);
    let mut arg: (U, U) = (0, 1);
    let mut ls: Vec<U> = Vec::new();
    for i in 0..v.len() { for j in i..v.len() { ls.push(v[i] as U + v[j] as U); } }
    ls.sort(); ls.dedup();
    for &l in &ls {
        for k in 0..l {                       // every numerator, no gcd filter, no symmetry shortcut
            let mut m = l;                    // min distance, in units of 1/l
            for &x in v {
                let r = (x as U * k) % l;
                let d = if r < l - r { r } else { l - r };
                if d < m { m = d; if m * bd <= bn * l { break; } }   // cannot beat the incumbent
            }
            if m * bd > bn * l { bn = m; bd = l; arg = (k, l); }
        }
    }
    let g = gcd(bn, bd).max(1);
    ((bn / g, bd / g), arg)
}
fn parse(s: &str) -> Vec<u64> { s.split(',').map(|x| x.trim().parse().expect("integer")).collect() }
/// rational-grid lower bound: max over t = p/q, q <= qmax, all p in 0..=q (independent of the candidate set)
fn grid(v: &[u64], qmax: u64) -> (U, U) {
    let (mut bn, mut bd): (U, U) = (0, 1);
    for q in 1..=qmax as U { for p in 0..=q {
        let mut m = q;
        for &x in v { let r = (x as U * p) % q; let d = if r < q - r { r } else { q - r }; if d < m { m = d; } }
        if m * bd > bn * q { bn = m; bd = q; } } }
    let g = gcd(bn, bd).max(1); (bn / g, bd / g)
}
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } }
fn selftest() -> bool {
    let controls: Vec<(Vec<u64>, (U, U))> = vec![
        (vec![1, 2, 3, 4, 5], (1, 6)), (vec![1, 3, 4, 7], (1, 5)), (vec![7, 19], (1, 2)),
        (vec![3, 4, 7, 11], (2, 9)), (vec![1, 4, 6, 7, 10, 11, 12, 13, 16, 17, 19, 23], (1, 9)),
        (vec![1, 5, 6, 11, 16, 17], (5, 33)), (vec![1, 2, 3, 4, 5, 7, 12], (1, 8)), (vec![2, 3, 6], (1, 3)),
        (vec![5], (1, 2)),
    ];
    let mut ok = true;
    for (v, e) in &controls {
        let (r, _) = ml(v); let g = grid(v, 200);
        let pass = r == *e && g == *e;
        println!("{:?} ML={}/{} expected {}/{} grid(q<=200)={}/{} {}", v, r.0, r.1, e.0, e.1, g.0, g.1, if pass { "OK" } else { "FAIL" });
        ok &= pass;
    }
    // 2000 random vectors, m = 2..6, speeds <= 40, seed fixed: ML must equal the grid maximum (all denominators <= 80 < 200)
    let mut rng = Rng(0x9E3779B97F4A7C15); let mut bad = 0;
    for _ in 0..2000 {
        let m = 2 + (rng.next() % 5) as usize; let mut v: Vec<u64> = vec![];
        while v.len() < m { let x = 1 + rng.next() % 40; if !v.contains(&x) { v.push(x); } }
        v.sort();
        let (r, _) = ml(&v); let g = grid(&v, 200);
        if r != g { bad += 1; println!("RANDOM MISMATCH {:?} ml={:?} grid={:?}", v, r, g); }
    }
    println!("random battery: {} mismatches of 2000", bad);
    ok && bad == 0
}

// =====================================================================================================
// additions: decision routine ge(v,p/q) (ML >= p/q), and the tests below
// =====================================================================================================
use std::collections::{HashMap, BTreeSet, BTreeMap};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use std::time::Instant;

fn gcdu(a: u64, b: u64) -> u64 { let (mut a, mut b) = (a, b); while b != 0 { let t = a % b; a = b; b = t; } a }
fn lt(a: (u64, u64), b: (u64, u64)) -> bool { (a.0 as u128) * (b.1 as u128) < (b.0 as u128) * (a.1 as u128) }
fn red(n: u64, d: u64) -> (u64, u64) { let g = gcdu(n, d).max(1); (n / g, d / g) }
fn ml_frac(v: &[u64]) -> (u64, u64) { let (r, _) = ml(v); (r.0 as u64, r.1 as u64) }

/// decision: ML(v) >= p/q ?  v sorted ascending.  Left endpoint of a component of the intersection is
/// t = (q k + p)/(q v_i) for some i, k in 0..v_i  (proof: the allowed set of speed i is the union of
/// [(qk+p)/(q v_i), (qk+q-p)/(q v_i)]; a component of the finite intersection starts at a left endpoint).
fn ge(v: &[u64], p: u64, q: u64) -> bool {
    for &vi in v {
        let den = q * vi; let lo = p * vi; let hi = (q - p) * vi;
        for k in 0..vi {
            let num = q * k + p; let mut ok = true;
            for &vj in v { let r = (num * vj) % den; if r < lo || r > hi { ok = false; break; } }
            if ok { return true; }
        }
    }
    false
}
fn sorted(mut v: Vec<u64>) -> Vec<u64> { v.sort(); v }

fn crosscheck(n: usize) -> usize {
    let mut rng = Rng(0xD2D2_1234_5678_9ABC); let mut bad = 0;
    for it in 0..n {
        let m = 3 + (rng.next() % 4) as usize; let vmax = if it % 2 == 0 { 40 } else { 300 };
        let mut v: Vec<u64> = vec![]; while v.len() < m { let x = 1 + rng.next() % vmax; if !v.contains(&x) { v.push(x); } }
        v.sort();
        let r = ml_frac(&v);
        for &(p, q) in &[(1u64, 4u64), (1, 5), (2, 7), (1, 8)] {
            let truth = !lt(r, (p, q));
            if ge(&v, p, q) != truth { bad += 1; println!("CROSSCHECK MISMATCH {:?} thr {}/{} ml {:?}", v, p, q, r); }
        }
    }
    println!("crosscheck ge vs ml_standard: {} random sets x 4 thresholds, {} mismatches", n, bad);
    bad
}

// ---------------------------------------------------------------------------------------------------
// Part A (maximiser sets M_u)
fn r1a() {
    let sets: Vec<(u64, Vec<u64>)> = vec![(5, vec![1, 2, 3, 4]), (5, vec![1, 3, 4, 7]), (7, vec![1, 2, 3, 4, 5, 6]),
        (8, vec![1, 2, 3, 4, 5, 6, 7]), (8, vec![1, 2, 3, 4, 5, 7, 12]), (8, vec![1, 4, 5, 6, 7, 11, 13])];
    for (j, u) in &sets {
        let j = *j;
        let r = ml_frac(u);
        println!("u={:?} j={} ML(exact standard)={}/{}  {}", u, j, r.0, r.1, if r == (1, j) { "OK =1/j" } else { "NOT 1/j !!" });
        let mut cand: BTreeSet<(u64, u64)> = BTreeSet::new();
        for &ui in u { let den = j * ui;
            for n in 0..=ui { for sg in [1i64, -1] { let num = (j * n) as i64 + sg; if num >= 0 && (num as u64) < den { cand.insert(red(num as u64, den)); } } } }
        let mut kept: Vec<(u64, u64)> = vec![]; let mut maxmin = (0u64, 1u64);
        for &(n, d) in &cand {
            // min_l || (n/d) u_l ||
            let mut mn = (d, d); // value mn.0/mn.1
            for &ul in u { let rr = (n * ul) % d; let dd = rr.min(d - rr); if lt((dd, d), (mn.0, mn.1)) { mn = (dd, d); } }
            if lt(maxmin, mn) { maxmin = mn; }
            if lt(mn, (1, j)) == false { kept.push((n, d)); }
        }
        let mm = red(maxmin.0, maxmin.1);
        let units: BTreeSet<(u64, u64)> = (1..j).filter(|&c| gcdu(c, j) == 1).map(|c| red(c, j)).collect();
        let keptset: BTreeSet<(u64, u64)> = kept.iter().cloned().collect();
        let dens: BTreeSet<u64> = keptset.iter().map(|x| x.1).collect();
        println!("   candidates={} kept(min>=1/j)={} max over candidates of min = {}/{} ; kept denominators {:?}", cand.len(), kept.len(), mm.0, mm.1, dens);
        println!("   kept == {{c/j : gcd(c,j)=1}} ? {}   kept={:?}", keptset == units, kept);
    }
    // negative control
    let u = vec![1u64, 2, 3, 5]; let r = ml_frac(&u);
    println!("NEG CONTROL u={:?}: ML={}/{} (must differ from 1/5): {}", u, r.0, r.1, if r != (1, 5) { "OK differs" } else { "FAIL equals 1/5" });
    let mut cand: BTreeSet<(u64, u64)> = BTreeSet::new();
    for &ui in &u { let den = 5 * ui; for n in 0..=ui { for sg in [1i64, -1] { let num = (5 * n) as i64 + sg; if num >= 0 && (num as u64) < den { cand.insert(red(num as u64, den)); } } } }
    let mut maxmin = (0u64, 1u64);
    for &(n, d) in &cand { let mut mn = (d, d); for &ul in &u { let rr = (n * ul) % d; let dd = rr.min(d - rr); if lt((dd, d), mn) { mn = (dd, d); } } if lt(maxmin, mn) { maxmin = mn; } }
    let mm = red(maxmin.0, maxmin.1);
    println!("   candidates at level 1/5 for {{1,2,3,5}}: max-min over the +-1/5 candidates = {}/{} (procedure reports a level-1/5 maximiser set only if this equals ML)", mm.0, mm.1);
}

// ---------------------------------------------------------------------------------------------------
// Part B (lambda_1, lambda_2 of the dual lattice, excess points)
fn deficient(j: u64, a: u64, x: &[u64], units: &[u64]) -> bool {
    let ja = j * a;
    for &c in units { for k in 0..a { let t = c + j * k; let mut ok = true;
        for &xl in x { let r = (t * xl) % ja; if r.min(ja - r) < a { ok = false; break; } }
        if ok { return false; } } }
    true
}
fn killed(j: u64, a: u64, x: &[u64]) -> bool { x.iter().any(|&xl| xl % (j * a) == 0) }
/// (lambda1^2, lambda2^2) of H = {m in Z^f : m.x = 0 mod a}; search box |m_l| <= a (complete: the lattice contains a*e_l, so both minima are at most a); l2 = -1 if f = 1
fn lam(a: i64, x: &[i64]) -> (i64, i64) {
    let f = x.len();
    let mut m = vec![-a; f];
    let mut best = i64::MAX; let mut v1: Vec<i64> = vec![];
    // pass 1
    loop {
        let mut s = 0i64; let mut nn = 0i64; let mut nz = false;
        for l in 0..f { s += m[l] * x[l]; nn += m[l] * m[l]; if m[l] != 0 { nz = true; } }
        if nz && s.rem_euclid(a) == 0 && nn < best { best = nn; v1 = m.clone(); }
        let mut i = 0; loop { if i == f { break; } if m[i] < a { m[i] += 1; break; } else { m[i] = -a; i += 1; } }
        if i == f { break; }
    }
    if f == 1 { return (best, -1); }
    let mut best2 = i64::MAX; m = vec![-a; f];
    loop {
        let mut s = 0i64; let mut nn = 0i64;
        for l in 0..f { s += m[l] * x[l]; nn += m[l] * m[l]; }
        if nn > 0 && nn < best2 && s.rem_euclid(a) == 0 {
            let mut indep = false;
            'o: for p in 0..f { for q in p + 1..f { if m[p] * v1[q] - m[q] * v1[p] != 0 { indep = true; break 'o; } } }
            if indep { best2 = nn; }
        }
        let mut i = 0; loop { if i == f { break; } if m[i] < a { m[i] += 1; break; } else { m[i] = -a; i += 1; } }
        if i == f { break; }
    }
    (best, best2)
}
/// is lambda2 > 10 ? exact: vectors of norm <= 10 have |m_l| <= 10
fn lam2_gt10(a: i64, x: &[i64]) -> bool {
    let f = x.len(); let r = 10i64.min(a * 10); let mut m = vec![-r; f]; let mut v1: Option<Vec<i64>> = None;
    loop {
        let mut s = 0i64; let mut nn = 0i64;
        for l in 0..f { s += m[l] * x[l]; nn += m[l] * m[l]; }
        if nn > 0 && nn <= 100 && s.rem_euclid(a) == 0 {
            match &v1 { None => v1 = Some(m.clone()), Some(v) => {
                for p in 0..f { for q in p + 1..f { if m[p] * v[q] - m[q] * v[p] != 0 { return false; } } } } }
        }
        let mut i = 0; loop { if i == f { break; } if m[i] < r { m[i] += 1; break; } else { m[i] = -r; i += 1; } }
        if i == f { break; }
    }
    true
}
fn canon(a: u64, x: &[u64]) -> Vec<u64> { let mut k: Vec<u64> = x.iter().map(|&t| { let r = t % a; r.min((a - r) % a) }).collect(); k.sort(); k }

fn r1b_case(j: u64, f: usize, amax: u64) {
    let units: Vec<u64> = (1..j).filter(|&c| gcdu(c, j) == 1).collect();
    let k0 = (f as f64) * (j as f64) / ((j - 2) as f64);
    let k1 = 2.0 * ((f - 1) as f64) * (f as f64).powf(1.5) * (j * j) as f64 / (3f64.sqrt() * ((j - 2) * (j - 4)) as f64);
    println!("=== case j={} f={} a<=20..{}  K0={:.3} K1={:.3}", j, f, amax, k0, k1);
    let mut hist: BTreeMap<(i64, i64), u64> = BTreeMap::new();
    let (mut viol1, mut viol3, mut alarms) = (0u64, 0u64, 0u64);
    let mut max_l2 = 0i64; let mut max_l1 = 0i64; let mut tot_exc = 0u64;
    let mut line = String::new();
    for a in 1..=amax {
        let ja = j * a; let mut x = vec![0u64; f]; let mut cnt_exc = 0u64; let mut cnt_def = 0u64; let mut cnt_kill = 0u64;
        let mut cache: HashMap<Vec<u64>, u64> = HashMap::new();
        loop {
            let kd = killed(j, a, &x);
            // only compute deficiency when needed: killed => deficient (checked), else deficient test
            let df = deficient(j, a, &x, &units);
            if kd { cnt_kill += 1; if !df { alarms += 1; } }
            if df { cnt_def += 1; if !kd { cnt_exc += 1; *cache.entry(canon(a, &x)).or_insert(0) += 1; } }
            let mut i = 0; loop { if i == f { break; } if x[i] + 1 < ja { x[i] += 1; break; } else { x[i] = 0; i += 1; } }
            if i == f { break; }
        }
        // lambda data per canonical class
        for (key, c) in &cache {
            let xs: Vec<i64> = key.iter().map(|&t| t as i64).collect();
            let (l1, l2) = lam(a as i64, &xs);
            *hist.entry((l1, l2)).or_insert(0) += *c;
            if l2 >= 0 && (l2 as f64) > k1 * k1 { viol1 += *c; }   // lambda2^2 > K1^2 ?  (P1 is on lambda2, not squared)
            if (l1 as f64) > k0 * k0 { viol3 += *c; }
            max_l2 = max_l2.max(l2); max_l1 = max_l1.max(l1);
        }
        tot_exc += cnt_exc;
        line.push_str(&format!("a={}:{} ", a, cnt_exc));
        let _ = (cnt_def, cnt_kill);
    }
    println!("excess counts (all x mod ja): {}", line);
    println!("total excess {}  alarms(killed but not deficient)={}  P1 violations (lambda2>K1)={}  P3 violations (lambda1>K0)={}", tot_exc, alarms, viol1, viol3);
    println!("max lambda1^2 over excess = {}   max lambda2^2 over excess = {}  (P2: lambda2<=3 means lambda2^2<=9: {})", max_l1, max_l2, if max_l2 <= 9 { "AGREE" } else { "DISAGREE" });
    let mut s = String::new();
    for ((l1, l2), c) in &hist { s.push_str(&format!("({},{}):{} ", l1, l2, c)); }
    println!("histogram of (lambda1^2, lambda2^2):count  {}", s);
}
fn r1b() {
    r1b_case(5, 3, 24);
    r1b_case(5, 4, 10);
    r1b_case(7, 4, 4);
    r1b_case(8, 4, 4);
    // f=2 instrument too
    r1b_case(5, 2, 30);
    r1b_case(7, 2, 30);
    r1b_case(8, 2, 30);
}
fn r1b_neg() {
    let mut rng = Rng(0xABCD_EF01_2345_6789);
    for &(f, amax, samples) in &[(2usize, 40u64, 2_000_000u64), (2, 400, 2_000_000), (3, 400, 400_000), (4, 400, 40_000)] {
        for &j in &[5u64, 7, 8] {
            let units: Vec<u64> = (1..j).filter(|&c| gcdu(c, j) == 1).collect();
            let (mut kept, mut exc, mut tried) = (0u64, 0u64, 0u64);
            for _ in 0..samples {
                if kept >= 100_000 { break; }
                tried += 1;
                let a = 1 + rng.next() % amax; let ja = j * a;
                let x: Vec<u64> = (0..f).map(|_| rng.next() % ja).collect();
                let xi: Vec<i64> = x.iter().map(|&t| t as i64).collect();
                if lam2_gt10(a as i64, &xi) { kept += 1; if deficient(j, a, &x, &units) && !killed(j, a, &x) { exc += 1; println!("EXCESS WITH lambda2>10: j={} a={} x={:?}", j, a, x); } }
            }
            println!("NEG CONTROL f={} j={} a<={}: sampled {}, with lambda2>10: {}, of those excess: {} (prediction 0)", f, j, amax, tried, kept, exc);
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// Part C (direct ML on the leaves)
fn r1c(f: usize, n: u64, nth: usize, label: &str) {
    for u in [[1u64, 2, 3, 4], [1, 3, 4, 7]] {
        let t0 = Instant::now();
        let maxu = u[3]; let amax = n / maxu;
        let next = AtomicU64::new(1);
        let glob = Mutex::new((vec![0u64; n as usize + 1], vec![0u64; n as usize + 1], vec![0u64; n as usize + 1], vec![0u64; n as usize + 1], Vec::<String>::new()));
        std::thread::scope(|s| { for _ in 0..nth { s.spawn(|| {
            let mut d = vec![0u64; n as usize + 1]; let mut kk = vec![0u64; n as usize + 1]; let mut tt = vec![0u64; n as usize + 1]; let mut al = vec![0u64; n as usize + 1];
            let mut ex: Vec<String> = vec![];
            loop {
                let a = next.fetch_add(1, Ordering::SeqCst); if a > amax { break; }
                let au: Vec<u64> = u.iter().map(|&t| a * t).collect(); let base = a * maxu; let ja = 5 * a;
                let mut handle = |xs: &[u64], mult: u64| {
                    let me = base.max(*xs.iter().max().unwrap());
                    let kl = xs.iter().any(|&t| t % ja == 0);
                    let mut v: Vec<u64> = au.clone(); v.extend_from_slice(xs); v.sort();
                    let df = !ge(&v, 1, 5);
                    tt[me as usize] += mult; if kl { kk[me as usize] += mult; } if df { d[me as usize] += mult; }
                    if df && !kl { if ex.len() < 20 { ex.push(format!("EXCESS a={} x={:?} u={:?}", a, xs, u)); } }
                    if kl && !df { al[me as usize] += mult; if ex.len() < 20 { ex.push(format!("ALARM killed-not-deficient a={} x={:?}", a, xs)); } }
                };
                if f == 1 { for x in 1..=n { if au.contains(&x) { continue; } handle(&[x], 1); } }
                else { for x1 in 1..=n { if au.contains(&x1) { continue; } for x2 in x1 + 1..=n { if au.contains(&x2) { continue; } handle(&[x1, x2], 2); } } }
            }
            let mut g = glob.lock().unwrap();
            for i in 0..=n as usize { g.0[i] += d[i]; g.1[i] += kk[i]; g.2[i] += tt[i]; g.3[i] += al[i]; }
            g.4.extend(ex);
        }); } });
        let g = glob.lock().unwrap();
        println!("--- {} leaf u={:?} f={} N={} runtime {:.1}s", label, u, f, n, t0.elapsed().as_secs_f64());
        let ns: Vec<u64> = if f == 1 { vec![300, 1000, 2000, 3000] } else { vec![50, 100, 150, 200, 250] };
        for &nn in &ns { if nn > n { continue; }
            let (mut dd, mut kk, mut tt, mut al) = (0u64, 0u64, 0u64, 0u64);
            for i in 0..=nn as usize { dd += g.0[i]; kk += g.1[i]; tt += g.2[i]; al += g.3[i]; }
            let nf = nn as f64; let main = if f == 1 { 0.2 * nf * nf.ln() } else { 0.4 * nf * nf * nf.ln() };
            let norm = if f == 1 { nf } else { nf * nf };
            println!("N={} total_points={} D={} K={} D==K:{} killed-not-deficient={} (K-main)/N^f={:.4}", nn, tt, dd, kk, dd == kk, al, (kk as f64 - main) / norm);
        }
        for s in &g.4 { println!("{}", s); }
    }
}
fn r1c_neg() {
    for &(f, n) in &[(1usize, 500u64), (2, 60)] {
        for u in [[1u64, 2, 3, 4], [1, 3, 4, 7]] {
            let amax = n / u[3]; let (mut tot, mut gt, mut dec) = (0u64, 0u64, 0u64);
            let mut chk = |xs: &[u64], au: &Vec<u64>| {
                let mut v = au.clone(); v.extend_from_slice(xs); v.sort(); let vmax = *v.last().unwrap();
                tot += 1;
                if ge(&v, 2 * vmax + 1, 10 * vmax) { gt += 1; }     // ML > 1/5  (ML=n/L>1/5 implies ML >= 1/5+1/(10 vmax) = (2vmax+1)/(10vmax))
                if !ge(&v, 1, 5) { dec += 1; }
            };
            for a in 1..=amax { let au: Vec<u64> = u.iter().map(|&t| a * t).collect();
                if f == 1 { for x in 1..=n { if au.contains(&x) { continue; } chk(&[x], &au); } }
                else { for x1 in 1..=n { if au.contains(&x1) { continue; } for x2 in x1 + 1..=n { if au.contains(&x2) { continue; } chk(&[x1, x2], &au); } } } }
            println!("NEG CONTROL (ML<=1/5 test) f={} N={} u={:?}: points {} ; ML>1/5: {} ; so count(ML<=1/5)={} == all points: {} ; (strict ML<1/5 count {} for reference)", f, n, u, tot, gt, tot - gt, tot - gt == tot, dec);
        }
    }
    // exact-ML sample check of ge on leaf points
    let mut rng = Rng(0x1357_9BDF_2468_ACE0); let mut bad = 0; let ns = 3000;
    for _ in 0..ns { let a = 1 + rng.next() % 62; let u = [1u64, 2, 3, 4]; let au: Vec<u64> = u.iter().map(|&t| t * a).collect();
        let x1 = 1 + rng.next() % 250; let x2 = 1 + rng.next() % 250; let mut v = au.clone(); v.push(x1); v.push(x2); v.sort(); v.dedup(); if v.len() != 6 { continue; }
        let r = ml_frac(&v); let truth = !lt(r, (1, 5)); if ge(&v, 1, 5) != truth { bad += 1; println!("MISMATCH {:?}", v); } }
    println!("leaf sample ge vs exact ml: {} mismatches of {}", bad, ns);
}

// ---------------------------------------------------------------------------------------------------
// Part D (enumeration of quadruples with ML<1/4)
fn expected(xmax: u64) -> HashMap<[u64; 4], (u64, u64)> {
    let mut m: HashMap<[u64; 4], (u64, u64)> = HashMap::new();
    let mut put = |v: [u64; 4], val: (u64, u64), m: &mut HashMap<[u64; 4], (u64, u64)>, what: &str| {
        let mut v = v; v.sort();
        if let Some(old) = m.get(&v) { if *old != val { println!("EXPECTED-LIST INCONSISTENCY {:?} {:?} vs {:?} ({})", v, old, val, what); } }
        m.insert(v, val);
    };
    let mut k = 1; while 4 * k <= xmax { put([1, 2, 3, 4 * k], red(k, 4 * k + 1), &mut m, "a"); k += 1; }
    if 14 <= xmax { put([1, 3, 4, 14], (4, 17), &mut m, "c"); }
    for x in 1..=xmax { for y in 1..=xmax { if x + 2 * y > xmax { break; } if x == y || gcdu(x, y) != 1 { continue; }
        let q2 = match (x % 4, y % 4) {   // Q = 2P
            (0, 1) => 2 * (2 * x + y), (0, 3) => 2 * (2 * x + 3 * y), (1, 0) => 2 * (x + 3 * y),
            (1, 3) => (x + 3 * y).max(2 * (2 * x + y)), (2, 1) => 2 * (x + 3 * y).max(2 * x + y),
            (2, 3) => 2 * (2 * x + 3 * y), (3, 0) => 2 * x + 3 * y, (3, 1) => 2 * (2 * x + 3 * y), _ => continue };
        put([x, y, x + y, x + 2 * y], red(q2 - 2, 4 * q2), &mut m, "b"); } }
    m
}
fn has_schur_or_doubling(v: &[u64; 4]) -> (bool, bool) {
    let mut s = false; let mut d = false;
    for i in 0..4 { for j in 0..4 { if i != j { if v[i] * 2 == v[j] { d = true; } for k in 0..4 { if k != i && k != j && v[i] + v[j] == v[k] { s = true; } } } } }
    (s, d)
}
fn enum_quads(xmax: u64, nth: usize, p: u64, q: u64) -> Vec<[u64; 4]> {
    let next = AtomicU64::new(1); let out = Mutex::new(Vec::<[u64; 4]>::new());
    std::thread::scope(|s| { for _ in 0..nth { s.spawn(|| { let mut loc = vec![];
        loop { let a = next.fetch_add(1, Ordering::SeqCst); if a + 3 > xmax { break; }
            for b in a + 1..=xmax - 2 { for c in b + 1..=xmax - 1 { for d in c + 1..=xmax {
                let v = [a, b, c, d];
                if !ge(&v, p, q) { if gcdu(gcdu(a, b), gcdu(c, d)) == 1 { loc.push(v); } } } } } }
        out.lock().unwrap().extend(loc); }); } });
    let mut r = out.into_inner().unwrap(); r.sort(); r
}
fn r2a(xmax: u64, nth: usize, outfile: &str, control: bool) {
    let t0 = Instant::now();
    let quads = enum_quads(xmax, nth, 1, 4);
    println!("X={}: primitive quadruples with ML<1/4 found by enumeration: {}  (time {:.1}s, threads {})", xmax, quads.len(), t0.elapsed().as_secs_f64(), nth);
    let exp = expected(xmax);
    let mut found: HashMap<[u64; 4], (u64, u64)> = HashMap::new();
    let mut w = String::new();
    for v in &quads { let r = ml_frac(v); found.insert(*v, r); w.push_str(&format!("{} {} {} {} {} {}\n", v[0], v[1], v[2], v[3], r.0, r.1)); }
    std::fs::write(outfile, w).unwrap();
    let (mut missing, mut extra, mut mism) = (0, 0, 0);
    for (v, val) in &exp { match found.get(v) { None => { missing += 1; println!("MISSING (listed, not found deficient) {:?} expected ML {:?}", v, val); }
        Some(r) => if r != val { mism += 1; println!("VALUE MISMATCH {:?} computed {:?} formula {:?}", v, r, val); } } }
    for (v, r) in &found { if !exp.contains_key(v) { extra += 1; println!("EXTRA (found ML<1/4, not in YGKB list) {:?} ML {:?}", v, r); } }
    println!("A1: listed={} found={} missing={} extra={}   A2: value mismatches={}", exp.len(), found.len(), missing, extra, mism);
    // A3
    let mut a3 = 0u64; for (v, r) in &found { if lt(*r, (21, 100)) { a3 += xmax / v[3]; } }
    println!("A3: #4-subsets of [{}] (all, incl. non-primitive) with ML<21/100 = {} ; floor(X/4)+floor(X/7) = {}", xmax, a3, xmax / 4 + xmax / 7);
    // A4
    let mut noschur = 0; for v in &found.keys().cloned().collect::<Vec<_>>() { let (s, d) = has_schur_or_doubling(v); if !s && !d { noschur += 1; println!("A4 NO SCHUR/DOUBLING {:?}", v); } }
    let nos = found.keys().filter(|v| !has_schur_or_doubling(v).0).count();
    println!("A4: sets with neither Schur triple nor doubling pair: {} ; sets without a Schur triple (may have doubling): {}", noschur, nos);
    let mut fam_a = 0; let mut fam_b = 0; let mut sp = 0; for v in found.keys() { if v[0] == 1 && v[1] == 2 && v[2] == 3 { fam_a += 1; } else if *v == [1, 3, 4, 14] { sp += 1; } else { fam_b += 1; } } 
    println!("   composition: {{1,2,3,4k}}: {} ; other V(x,y): {} ; sporadic {{1,3,4,14}}: {}", fam_a, fam_b, sp);
    if control {
        let t1 = Instant::now();
        let q2 = enum_quads(xmax, nth, 2, 7);
        let outside = q2.iter().filter(|v| !exp.contains_key(*v)).count();
        println!("NEG CONTROL threshold 2/7: primitive quadruples with ML<2/7: {} ; of them outside the 1/4 list: {} (must be >0)  time {:.1}s", q2.len(), outside, t1.elapsed().as_secs_f64());
        let ex: Vec<&[u64;4]> = q2.iter().filter(|v| !exp.contains_key(*v)).take(8).collect();
        println!("   first outside: {:?}", ex);
    }
}

// ---------------------------------------------------------------------------------------------------
// Part E (plane lists)
#[derive(Clone)] struct Pl { m: [i64; 3], forms: [[i64; 2]; 4], d: i64, lam: (i64, i64), pos: bool }
fn kernel_basis(m: [i64; 3]) -> ([i64; 3], [i64; 3]) {
    let mut cols = [[1i64, 0, 0], [0, 1, 0], [0, 0, 1]]; let mut val = m;
    loop {
        let nz: Vec<usize> = (0..3).filter(|&i| val[i] != 0).collect();
        if nz.len() <= 1 { break; }
        let p = *nz.iter().min_by_key(|&&i| val[i].abs()).unwrap();
        for &i in &nz { if i != p { let q = val[i] / val[p]; val[i] -= q * val[p]; for t in 0..3 { cols[i][t] -= q * cols[p][t]; } } }
    }
    let z: Vec<usize> = (0..3).filter(|&i| val[i] == 0).collect();
    assert!(z.len() == 2, "m must be nonzero");
    let (mut c1, mut c2) = (cols[z[0]], cols[z[1]]);
    // Gauss reduction (Euclidean)
    let dot = |a: [i64; 3], b: [i64; 3]| a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
    loop { if dot(c1, c1) > dot(c2, c2) { std::mem::swap(&mut c1, &mut c2); }
        let n1 = dot(c1, c1); let dd = dot(c1, c2); if 2 * dd.abs() <= n1 { break; } let mu = ((dd as f64) / (n1 as f64)).round() as i64;
        if mu == 0 { break; } for t in 0..3 { c2[t] -= mu * c1[t]; } }
    (c1, c2)
}
fn lambda_exact(w: &[[i64; 2]; 4]) -> (i64, i64) {
    let mut best: (i128, i128) = (0, 1);
    let mut eval = |y1: i128, y2: i128, den: i128, best: &mut (i128, i128)| {
        let den = den.abs(); let mut mn: (i128, i128) = (den, den);   // value = mn.0/den
        for i in 0..4 { let num = w[i][0] as i128 * y1 + w[i][1] as i128 * y2; let r = num.rem_euclid(den); let d = r.min(den - r); if d < mn.0 { mn.0 = d; } }
        if mn.0 * best.1 > best.0 * den { *best = (mn.0, den); }
    };
    let tris = [[0usize, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]];
    for tri in tris { for sb in [1i64, -1] { for sc in [1i64, -1] {
        let s = [1i64, sb, sc];
        let mm: [[i128; 3]; 3] = [[w[tri[0]][0] as i128, w[tri[0]][1] as i128, -(s[0] as i128)], [w[tri[1]][0] as i128, w[tri[1]][1] as i128, -(s[1] as i128)], [w[tri[2]][0] as i128, w[tri[2]][1] as i128, -(s[2] as i128)]];
        let cof = |r: usize, c: usize| -> i128 { let rs: Vec<usize> = (0..3).filter(|&i| i != r).collect(); let cs: Vec<usize> = (0..3).filter(|&i| i != c).collect();
            let v = mm[rs[0]][cs[0]] * mm[rs[1]][cs[1]] - mm[rs[0]][cs[1]] * mm[rs[1]][cs[0]]; if (r + c) % 2 == 0 { v } else { -v } };
        let det = mm[0][0] * cof(0, 0) + mm[0][1] * cof(0, 1) + mm[0][2] * cof(0, 2);
        if det == 0 { continue; }
        // inverse = adj/det, adj[i][j] = cof(j,i); y = inv * n, we need y1 (row 0) and y2 (row 1)
        let a1 = [cof(0, 0), cof(1, 0), cof(2, 0)]; let a2 = [cof(0, 1), cof(1, 1), cof(2, 1)];
        let bnd: Vec<i128> = (0..3).map(|i| (w[tri[i]][0].abs() + w[tri[i]][1].abs() + 1) as i128).collect();
        let sg = if det < 0 { -1i128 } else { 1 };
        for n0 in -bnd[0]..=bnd[0] { for n1 in -bnd[1]..=bnd[1] { for n2 in -bnd[2]..=bnd[2] {
            let y1 = sg * (a1[0] * n0 + a1[1] * n1 + a1[2] * n2); let y2 = sg * (a2[0] * n0 + a2[1] * n1 + a2[2] * n2);
            eval(y1, y2, det, &mut best); } } }
    } } }
    // lambda = 1/2 candidates from pairs
    for a in 0..4 { for b in a + 1..4 {
        let det = w[a][0] as i128 * w[b][1] as i128 - w[a][1] as i128 * w[b][0] as i128; if det == 0 { continue; }
        let sg = if det < 0 { -1i128 } else { 1 };
        let bnd = [(w[a][0].abs() + w[a][1].abs() + 1) as i128, (w[b][0].abs() + w[b][1].abs() + 1) as i128];
        for n0 in -bnd[0]..=bnd[0] { for n1 in -bnd[1]..=bnd[1] {
            let r0 = 2 * n0 + 1; let r1 = 2 * n1 + 1;   // w_a y = r0/2, w_b y = r1/2
            let y1 = sg * (w[b][1] as i128 * r0 - w[a][1] as i128 * r1); let y2 = sg * (-(w[b][0] as i128) * r0 + w[a][0] as i128 * r1);
            eval(y1, y2, 2 * det, &mut best); } } } }
    let g = gcdu(best.0 as u64, best.1 as u64).max(1) as i128;
    ((best.0 / g) as i64, (best.1 / g) as i64)
}
fn lambda_grid(w: &[[i64; 2]; 4], qmax: i64) -> (i64, i64) {
    let mut best = (0i64, 1i64);
    for q in 1..=qmax { for y1 in 0..q { for y2 in 0..q { let mut mn = q;
        for i in 0..4 { let r = (w[i][0] * y1 + w[i][1] * y2).rem_euclid(q); mn = mn.min(r.min(q - r)); }
        if mn * best.1 > best.0 * q { best = (mn, q); } } } }
    let g = gcdu(best.0 as u64, best.1 as u64).max(1) as i64; (best.0 / g, best.1 / g)
}
fn has_positive_point(w: &[[i64; 2]; 4]) -> bool {
    let mut cands: Vec<[i64; 2]> = vec![];
    for i in 0..4 { cands.push(w[i]); cands.push([-w[i][0], -w[i][1]]); }
    let perp: Vec<[i64; 2]> = (0..4).flat_map(|i| vec![[-w[i][1], w[i][0]], [w[i][1], -w[i][0]]]).collect();
    for i in 0..perp.len() { for j in 0..perp.len() { cands.push([perp[i][0] + perp[j][0], perp[i][1] + perp[j][1]]); } cands.push(perp[i]); }
    cands.iter().any(|y| w.iter().all(|f| f[0] * y[0] + f[1] * y[1] > 0))
}
fn build_plane(m: [i64; 3], rows: &[[i64; 3]; 4]) -> Option<Pl> {
    let (c1, c2) = kernel_basis(m);
    let mut forms = [[0i64; 2]; 4];
    for i in 0..4 { forms[i] = [rows[i][0] * c1[0] + rows[i][1] * c1[1] + rows[i][2] * c1[2], rows[i][0] * c2[0] + rows[i][1] * c2[1] + rows[i][2] * c2[2]]; }
    if forms.iter().any(|f| f[0] == 0 && f[1] == 0) { return None; }
    let mut d = 0; for i in 0..4 { for j in i + 1..4 { d = d.max((forms[i][0] * forms[j][1] - forms[i][1] * forms[j][0]).abs()); } }
    let lam = lambda_exact(&forms);
    let pos = has_positive_point(&forms);
    Some(Pl { m, forms, d, lam, pos })
}
fn canon_sign(m: [i64; 3]) -> [i64; 3] { for i in 0..3 { if m[i] > 0 { return m; } if m[i] < 0 { return [-m[0], -m[1], -m[2]]; } } m }
fn r2b() {
    let t0 = Instant::now();
    let srows = [[1i64, 0, 0], [0, 1, 0], [1, 1, 0], [0, 0, 1]];
    let drows = [[1i64, 0, 0], [2, 0, 0], [0, 1, 0], [0, 0, 1]];
    let mut planes: Vec<(char, Pl)> = vec![]; let mut skipped = 0;
    for m1 in -17i64..=17 { for m2 in -9i64..=9 { for m3 in -5i64..=5 {
        let m = [m1, m2, m3]; if m == [0, 0, 0] || canon_sign(m) != m { continue; }
        if gcdu(gcdu(m1.unsigned_abs(), m2.unsigned_abs()), m3.unsigned_abs()) != 1 { continue; }
        // S: (1/4) max(|m1|,|m2|,|m1-m2|) + |m3|/2 <= 1 + 2/sqrt3  <=>  max(..) + 2|m3| <= 4 + 8/sqrt3 = 8.6188 -> integer <= 8
        let t = m1.abs().max(m2.abs()).max((m1 - m2).abs()) + 2 * m3.abs();
        if t <= 8 && !(m2 == 0 && m3 == 0) && !(m1 == 0 && m3 == 0) && !(m1 == 0 && m2 == 0) {
            match build_plane(m, &srows) { Some(p) => planes.push(('S', p)), None => skipped += 1 } }
        // D: |m1|/8 + (|m2|+|m3|)/2 <= 1+2/sqrt3  <=> |m1| + 4(|m2|+|m3|) <= 8 + 16/sqrt3 = 17.24 -> integer <= 17
        let t2 = m1.abs() + 4 * (m2.abs() + m3.abs());
        if t2 <= 17 && !(m2 == 0 && m3 == 0) { match build_plane(m, &drows) { Some(p) => planes.push(('D', p)), None => skipped += 1 } }
    } } }
    println!("planes built: S={} D={}  (skipped for zero form: {})  time {:.1}s", planes.iter().filter(|p| p.0 == 'S').count(), planes.iter().filter(|p| p.0 == 'D').count(), skipped, t0.elapsed().as_secs_f64());
    // enumeration sanity: bounds not truncated by the m1,m2,m3 box: S needs |m3|<=4, |m1|,|m2|<=8; D needs |m1|<=17 (box 9 TRUNCATES D!)
    let mut gridbad = 0;
    for (_, p) in &planes { let g = lambda_grid(&p.forms, 36); if lt((p.lam.0 as u64, p.lam.1 as u64), (g.0 as u64, g.1 as u64)) { gridbad += 1; println!("GRID EXCEEDS LAMBDA (bug) m={:?} forms={:?} lam={:?} grid={:?}", p.m, p.forms, p.lam, g); } }
    println!("grid cross-check (q<=36): planes where grid maximum exceeds exact Lambda: {}", gridbad);
    for kind in ['S', 'D'] {
        let ps: Vec<&Pl> = planes.iter().filter(|p| p.0 == kind).map(|p| &p.1).collect();
        let crit: Vec<&&Pl> = ps.iter().filter(|p| p.lam == (1, 4)).collect();
        println!("--- {} hyperplane: {} planes; with Lambda<1/4: {}", kind, ps.len(), ps.iter().filter(|p| lt((p.lam.0 as u64, p.lam.1 as u64), (1, 4))).count());
        println!("critical (Lambda=1/4) planes: {}", crit.len());
        for p in &crit { println!("   m={:?} forms={:?} D={} positive-point={}", p.m, p.forms, p.d, p.pos); }
        let mut nc: Vec<&&Pl> = ps.iter().filter(|p| lt((1, 4), (p.lam.0 as u64, p.lam.1 as u64))).collect();
        nc.sort_by(|a, b| (a.lam.0 * b.lam.1).cmp(&(b.lam.0 * a.lam.1)));
        println!("non-critical: {} ; smallest Lambda values:", nc.len());
        for p in nc.iter().take(8) { println!("   m={:?} Lambda={}/{} D={} pos={}", p.m, p.lam.0, p.lam.1, p.d, p.pos); }
        let minlam = nc[0].lam; println!("min Lambda over non-critical = {}/{}  (B2 predicts >= 2/7: {})", minlam.0, minlam.1, if !lt((minlam.0 as u64, minlam.1 as u64), (2, 7)) { "AGREE" } else { "DISAGREE" });
        let h = |p: &Pl| p.d as f64 / (2.0 * (p.lam.0 as f64 / p.lam.1 as f64 - 0.25));
        let mut hs: Vec<(f64, &Pl)> = nc.iter().map(|p| (h(**p), **p)).collect();
        hs.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
        println!("max H over all non-critical planes: top 5:"); for (x, p) in hs.iter().take(5) { println!("   H={:.3} m={:?} Lambda={}/{} D={} pos={}", x, p.m, p.lam.0, p.lam.1, p.d, p.pos); }
        let hp: Vec<&(f64, &Pl)> = hs.iter().filter(|(_, p)| p.pos).collect();
        println!("max H over non-critical planes containing positive points: top 5:"); for (x, p) in hp.iter().take(5) { println!("   H={:.3} m={:?} Lambda={}/{} D={} forms={:?}", x, p.m, p.lam.0, p.lam.1, p.d, p.forms); }
    }
    // B4
    for (_, p) in &planes { if p.m == [2, 4, -1] { println!("B4: S-plane m=(2,4,-1) (=(-2,-4,1) up to sign): Lambda={}/{} D={} forms={:?}", p.lam.0, p.lam.1, p.d, p.forms); } }
    println!("total time {:.1}s", t0.elapsed().as_secs_f64());
}

// ---------------------------------------------------------------------------------------------------
// Part F (scaling function Psi)
#[derive(Clone, Copy, Debug)] struct Q { n: i128, d: i128 }
fn qn(n: i128, d: i128) -> Q { let (mut n, mut d) = (n, d); if d < 0 { n = -n; d = -d; } let mut a = n.abs(); let mut b = d; while b != 0 { let t = a % b; a = b; b = t; } let g = a.max(1); Q { n: n / g, d: d / g } }
impl Q { fn add(self, o: Q) -> Q { qn(self.n * o.d + o.n * self.d, self.d * o.d) } fn sub(self, o: Q) -> Q { qn(self.n * o.d - o.n * self.d, self.d * o.d) }
    fn mul(self, o: Q) -> Q { qn(self.n * o.n, self.d * o.d) } fn div(self, o: Q) -> Q { qn(self.n * o.d, self.d * o.n) } fn f(self) -> f64 { self.n as f64 / self.d as f64 }
    fn le0(self) -> bool { self.n <= 0 } fn lt0(self) -> bool { self.n < 0 } }
fn clip(poly: &Vec<(Q, Q)>, a: Q, b: Q, r: Q) -> Vec<(Q, Q)> {   // keep a X + b Y <= r
    let mut out = vec![]; let n = poly.len();
    for i in 0..n { let p = poly[i]; let qq = poly[(i + 1) % n];
        let fp = a.mul(p.0).add(b.mul(p.1)).sub(r); let fq = a.mul(qq.0).add(b.mul(qq.1)).sub(r);
        if fp.le0() { out.push(p); }
        if (fp.lt0() && !fq.le0()) || (!fp.le0() && fq.lt0()) { let t = fp.div(fp.sub(fq)); out.push((p.0.add(t.mul(qq.0.sub(p.0))), p.1.add(t.mul(qq.1.sub(p.1))))); } }
    out
}
fn area(poly: &Vec<(Q, Q)>) -> Q { let mut s = qn(0, 1); let n = poly.len(); if n < 3 { return s; }
    for i in 0..n { let p = poly[i]; let q = poly[(i + 1) % n]; s = s.add(p.0.mul(q.1).sub(q.0.mul(p.1))); } let s = if s.n < 0 { qn(-s.n, s.d) } else { s }; s.div(qn(2, 1)) }
fn class_forms(c: (u64, u64)) -> Vec<(Q, Q)> {  // P = max of these linear forms (coefficients of X, Y)
    let h = |a: i128, b: i128, d: i128, e: i128| (qn(a, b), qn(d, e));
    match c { (0, 1) => vec![h(2, 1, 1, 1)], (0, 3) => vec![h(2, 1, 3, 1)], (1, 0) => vec![h(1, 1, 3, 1)], (1, 3) => vec![h(1, 2, 3, 2), h(2, 1, 1, 1)],
        (2, 1) => vec![h(1, 1, 3, 1), h(2, 1, 1, 1)], (2, 3) => vec![h(2, 1, 3, 1)], (3, 0) => vec![h(1, 1, 3, 2)], (3, 1) => vec![h(2, 1, 3, 1)], _ => panic!() }
}
const CLASSES: [(u64, u64); 8] = [(0, 1), (0, 3), (1, 0), (1, 3), (2, 1), (2, 3), (3, 0), (3, 1)];
fn s_of_r(r: Q) -> Q {
    let mut tot = qn(0, 1);
    for c in CLASSES { let mut poly = vec![(qn(0, 1), qn(0, 1)), (qn(1, 1), qn(0, 1)), (qn(0, 1), qn(1, 2))];
        for (a, b) in class_forms(c) { poly = clip(&poly, a, b, r); }
        tot = tot.add(area(&poly)); }
    tot
}
fn psi(an: i128, ad: i128) -> f64 {   // alpha = an/ad
    let pi2 = std::f64::consts::PI * std::f64::consts::PI;
    let mut sum = 0.0; let mut part = 0.0; let gmax = (8 * an / ad + 2).max(1) as i128;
    for g in 1..=gmax { let r = qn(g * ad, 4 * an); // R = g/(4 alpha)
        let s = if r.n >= 2 * r.d { 2.0 } else { s_of_r(r).f() }; let w = 1.0 / ((g * g) as f64); sum += w * s; part += w; }
    // tail: for g > gmax, R >= 2 so S = 2 exactly
    sum += 2.0 * (pi2 / 6.0 - part);
    12.0 / pi2 * sum
}
fn count_formula(n: u64, alphas: &[(i128, i128)], pairs_upto: u64) -> Vec<u64> {
    let _ = pairs_upto; let mut cnt = vec![0u64; alphas.len()];
    for (i, &(an, ad)) in alphas.iter().enumerate() {
        // family (a): 4k+1 < N/(4 alpha)  <=> N*ad > 4*an*(4k+1)
        let mut k = 1u64; while 4 * k <= n { if (n as i128) * ad > 4 * an * (4 * k + 1) as i128 { cnt[i] += n / (4 * k); } k += 1; }
        if 14 <= n && (n as i128) * ad > 68 * an { cnt[i] += n / 14; }
    }
    for x in 1..=n { let mut y = 1; while x + 2 * y <= n { if x != y && gcdu(x, y) == 1 {
        let q2 = match (x % 4, y % 4) { (0, 1) => 2 * (2 * x + y), (0, 3) => 2 * (2 * x + 3 * y), (1, 0) => 2 * (x + 3 * y), (1, 3) => (x + 3 * y).max(2 * (2 * x + y)),
            (2, 1) => 2 * (x + 3 * y).max(2 * x + y), (2, 3) => 2 * (2 * x + 3 * y), (3, 0) => 2 * x + 3 * y, (3, 1) => 2 * (2 * x + 3 * y), _ => 0 };
        if q2 != 0 && !(x == 2 && y == 1) {
            for (i, &(an, ad)) in alphas.iter().enumerate() { if (n as i128) * ad > 2 * an * q2 as i128 { cnt[i] += n / (x + 2 * y); } } } }
        y += 1; } }
    cnt
}
fn binom4(n: u64) -> f64 { let n = n as f64; n * (n - 1.0) * (n - 2.0) * (n - 3.0) / 24.0 }
fn r2c(quadfile: &str) {
    println!("C1: Psi(alpha) (rational polygon areas, g sum closed form with exact tail S=2 for R>=2):");
    for &(an, ad) in &[(1i128, 20i128), (1, 8), (1, 5), (1, 2), (1, 1), (2, 1), (5, 1), (20, 1), (100, 1), (1000, 1)] {
        let a = an as f64 / ad as f64; let p = psi(an, ad);
        println!("   alpha={:<8} Psi={:.10}  alpha*Psi={:.6}", a, p, a * p); }
    println!("   predictions: Psi(0.05)=Psi(0.125)=4 ; alpha*Psi -> 0.93797 (3/pi^2*3.0857=0.9379..)");
    let sigma = 5.0 * (4.0f64 / 3.0).ln() + 2.0 / 3.0 * 2f64.ln() + 1.5f64.ln() + (8.0f64 / 5.0).ln() / 3.0 + 1.2f64.ln() + (14.0f64 / 5.0).ln() / 3.0 + 2.0 * (21.0f64 / 20.0).ln();
    println!("   Sigma (closed form) = {:.6}; 3/pi^2*Sigma = {:.6}", sigma, 3.0 / (std::f64::consts::PI * std::f64::consts::PI) * sigma);
    // direct numerical Sigma = sum_c int dXdY / P_c via midpoint rule on fine grid for independent check
    {
        let m = 4000; let mut tot = 0.0;
        for c in CLASSES { let fs = class_forms(c); let mut s = 0.0;
            for i in 0..m { for j in 0..m { let x = (i as f64 + 0.5) / m as f64; let y = (j as f64 + 0.5) / m as f64 * 0.5; if x + 2.0 * y > 1.0 { continue; }
                let mut p = 0.0f64; for (a, b) in &fs { p = p.max(a.f() * x + b.f() * y); } s += 1.0 / p; } }
            tot += s * (1.0 / m as f64) * (0.5 / m as f64); }
        println!("   independent midpoint-rule Sigma (4000^2 grid per class) = {:.5}", tot);
    }
    let alphas: Vec<(i128, i128)> = vec![(1, 8), (1, 2), (1, 1), (2, 1), (5, 1)];
    println!("C2: formula counts; N^2*P vs Psi (P = #subsets / C(N,4))");
    for &n in &[4000u64, 8000, 16000] { let t0 = Instant::now(); let c = count_formula(n, &alphas, n);
        for (i, &(an, ad)) in alphas.iter().enumerate() { let v = (n as f64).powi(2) * c[i] as f64 / binom4(n); let p = psi(an, ad);
            println!("   N={} alpha={} count={} N^2P={:.5} Psi={:.5} gap={:.5} rel={:.4}%", n, an as f64 / ad as f64, c[i], v, p, v - p, 100.0 * (v - p) / p); }
        println!("   (time {:.1}s)", t0.elapsed().as_secs_f64()); }
    println!("C3: direct exact counts at N=250 (from Part A list) vs formula");
    if let Ok(txt) = std::fs::read_to_string(quadfile) {
        let mut quads: Vec<([u64; 4], (u64, u64))> = vec![];
        for l in txt.lines() { let t: Vec<u64> = l.split_whitespace().map(|x| x.parse().unwrap()).collect(); if t.len() == 6 { quads.push(([t[0], t[1], t[2], t[3]], (t[4], t[5]))); } }
        let n = 250u64;
        let alphas2: Vec<(i128, i128)> = vec![(1, 2), (2, 1)]; let c = count_formula(n, &alphas2, n);
        for (i, &(an, ad)) in alphas2.iter().enumerate() {
            // threshold 1/4 - alpha/N = (N ad - 4 an)/(4 N ad)
            let thr = ((n as i128 * ad - 4 * an) as u64, (4 * n as i128 * ad) as u64);
            let mut direct = 0u64; for (v, r) in &quads { if lt(*r, thr) { direct += n / v[3]; } }
            println!("   alpha={} threshold={}/{}: direct count {} ; formula count {} ; {}", an as f64 / ad as f64, thr.0, thr.1, direct, c[i], if direct == c[i] { "AGREE" } else { "DISAGREE" }); }
    } else { println!("   quad file {} missing", quadfile); }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("");
    if cmd != "selftest" { println!("[selftest]"); let ok = selftest(); println!("selftest {}", if ok { "PASS" } else { "FAIL" }); if !ok { std::process::exit(1); } }
    match cmd {
        "selftest" => { let ok = selftest(); let bad = crosscheck(10000); println!("{}", if ok && bad == 0 { "PASS" } else { "FAIL" }); }
        "crosscheck" => { crosscheck(10000); }
        "r1a" => r1a(),
        "r1b" => r1b(),
        "r1bneg" => r1b_neg(),
        "r1c1" => r1c(1, 3000, 4, "f=1"),
        "r1c2" => r1c(2, 250, 4, "f=2"),
        "r1cneg" => r1c_neg(),
        "r2a" => { let x: u64 = args[2].parse().unwrap(); let nth: usize = args[3].parse().unwrap(); r2a(x, nth, &args[4], args.get(5).is_some()); }
        "r2b" => r2b(),
        "r2c" => r2c(&args[2]),
        _ => println!("unknown"),
    }
}
