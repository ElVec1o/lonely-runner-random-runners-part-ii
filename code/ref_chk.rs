// Independent checks (independent checks). Exact integer arithmetic where it matters. Subcommands: tri | plane | phi | cl | cn | chi
use std::env;
type U = u128;
fn gcd(a: u64, b: u64) -> u64 { if b == 0 { a } else { gcd(b, a % b) } }

// exact ML (every numerator, candidate L = sum of two speeds), returns (num,den) unreduced best
fn ml(v: &[u64]) -> (U, U) {
    let (mut bn, mut bd): (U, U) = (0, 1);
    let mut ls: Vec<U> = vec![];
    for i in 0..v.len() { for j in i..v.len() { ls.push(v[i] as U + v[j] as U); } }
    ls.sort(); ls.dedup();
    for &l in &ls { for k in 0..l {
        let mut m = l;
        for &x in v { let r = (x as U * k) % l; let d = if r < l - r { r } else { l - r }; if d < m { m = d; if m * bd <= bn * l { break; } } }
        if m * bd > bn * l { bn = m; bd = l; }
    } }
    let g = gcd(bn as u64, bd as u64).max(1) as U; (bn / g, bd / g)
}
// is there t with all ||t v|| >= 1/3 ?  (ML >= 1/3)
fn ge_third(v: &[u64]) -> bool {
    let mut ls: Vec<U> = vec![];
    for i in 0..v.len() { for j in i..v.len() { ls.push(v[i] as U + v[j] as U); } }
    ls.sort(); ls.dedup();
    for &l in &ls { for k in 0..l {
        let mut ok = true;
        for &x in v { let r = (x as U * k) % l; let d = if r < l - r { r } else { l - r }; if 3 * d < l { ok = false; break; } }
        if ok { return true; }
    } }
    false
}
fn cls_pred(a: u64, b: u64, c: u64) -> Option<(U, U)> {
    // sorted a<b<c primitive; predicted ML if ML<1/3 else None
    if a + b == c && (a % 3) != (b % 3) {
        let p1 = 2 * a + b; let p2 = a + 2 * b;
        let p = if p1 % 3 == 1 { p1 } else { assert!(p2 % 3 == 1); p2 };
        // 1/3 - 1/(3P) = (P-1)/(3P)
        return Some(((p - 1) as U, (3 * p) as U));
    }
    if a == 1 && b == 2 && c % 3 == 0 { let s = c / 3; return Some((s as U, (3 * s + 1) as U)); }
    None
}
fn tri(n: u64) {
    let (mut tot, mut lt, mut mism, mut valbad) = (0u64, 0u64, 0u64, 0u64);
    let mut maxsporadic = 0u64;
    for c in 3..=n { for b in 2..c { for a in 1..b {
        if gcd(gcd(a, b), c) != 1 { continue; }
        tot += 1;
        let v = [a, b, c];
        let pred = cls_pred(a, b, c);
        let lt3 = !ge_third(&v);
        if lt3 { lt += 1; }
        if lt3 != pred.is_some() { mism += 1; if mism < 10 { println!("MISMATCH {:?} lt3={} pred={:?}", v, lt3, pred); } }
        if lt3 && pred.is_none() { maxsporadic = maxsporadic.max(c); }
        if lt3 && pred.is_some() {
            let (pn, pd) = pred.unwrap(); let (mn, md) = ml(&v);
            if mn * pd != pn * md { valbad += 1; if valbad < 10 { println!("VALUE MISMATCH {:?} ml={}/{} pred={}/{}", v, mn, md, pn, pd); } }
        }
    } } }
    println!("tri N={}: primitive triples {} ; ML<1/3: {} ; classification mismatches {} ; value mismatches {} ; max entry of any sporadic {}", n, tot, lt, mism, valbad, maxsporadic);
}
// plane lemma check: v primitive positive triple, k primitive with k.v=0, |k|inf<=K ; Lambda(k^perp)
fn plane(n: u64, kmax: i64) {
    let mut checked = 0u64; let mut viol = 0u64; let mut worst = (0i128, 1i128, vec![0u64; 3], vec![0i64; 3]);
    let mut cnt_ml_lt = 0u64;
    for c in 3..=n { for b in 2..c { for a in 1..b {
        if gcd(gcd(a, b), c) != 1 { continue; }
        let v = [a as i64, b as i64, c as i64];
        // relations
        let mut rels: Vec<[i64; 3]> = vec![];
        for k1 in -kmax..=kmax { for k2 in -kmax..=kmax {
            // k3 = -(k1 a + k2 b)/c
            let s = k1 * v[0] + k2 * v[1]; if s % v[2] != 0 { continue; }
            let k3 = -s / v[2]; if k3.abs() > kmax { continue; }
            if k1 == 0 && k2 == 0 && k3 == 0 { continue; }
            if gcd(gcd(k1.unsigned_abs(), k2.unsigned_abs()), k3.unsigned_abs()) != 1 { continue; }
            if (k1 > 0) || (k1 == 0 && k2 > 0) || (k1 == 0 && k2 == 0 && k3 > 0) { rels.push([k1, k2, k3]); }
        } }
        if rels.is_empty() { continue; }
        let (mn, md) = ml(&[a, b, c]); let (mn, md) = (mn as i128, md as i128);
        for k in rels {
            let l1: i64 = k.iter().map(|x| x.abs()).sum(); let sum: i64 = k.iter().sum();
            let linf = k.iter().map(|x| x.abs()).max().unwrap();
            // Lambda
            let (ln, ld): (i128, i128) = if sum % 2 == 0 { (1, 2) } else { ((l1 - 1) as i128, (2 * l1) as i128) };
            // skip k = +-e_i : not possible with positive v
            if mn * ld >= ln * md { continue; } // need ML < Lambda
            cnt_ml_lt += 1;
            checked += 1;
            // bound: |v|inf <= linf / (2 (Lambda - ML)) ; ratio R = 2 (Lambda-ML) |v|inf / linf <= 1
            // Lambda - ML = (ln*md - mn*ld)/(ld*md)
            let num = 2 * (ln * md - mn * ld) * (c as i128); let den = (ld * md) * (linf as i128);
            if num > den { viol += 1; if viol < 10 { println!("VIOLATION v={:?} k={:?}", v, k); } }
            // track worst ratio num/den
            if num * worst.1 > worst.0 * den { worst = (num, den, vec![a, b, c], k.to_vec()); }
        }
    } } }
    println!("plane N={} kmax={}: pairs (v,k) with ML(v)<Lambda(k^perp): {}, violations {}, worst ratio {}/{} = {:.4} at v={:?} k={:?}", n, kmax, checked, viol, worst.0, worst.1, worst.0 as f64 / worst.1 as f64, worst.2, worst.3);
    let _ = cnt_ml_lt;
}
// Phi(a) check from classification
fn phi_fn(a: f64) -> f64 {
    let pi2 = std::f64::consts::PI * std::f64::consts::PI;
    let mut s = 0.0;
    for g in 1..200000u64 { let r = g as f64 / (3.0 * a); let aa = if r <= 1.0 { r * r / 4.0 } else if r <= 2.0 { 0.5 - (2.0 - r) * (2.0 - r) / 4.0 } else { 0.5 }; s += aa / ((g * g) as f64); }
    27.0 / (2.0 * pi2) * s
}
fn phi(n: u64) {
    // count 3-sets in [n] with ML < 1/3 - a/n using classification; compare n*count/C(n,3) with Phi(a)
    // ML values: primitive triples times g
    let mut vals: Vec<(f64, u64)> = vec![]; // (P or equivalent threshold param -> store ML as f64, maxentry)
    for x in 1..n { for y in (x + 1)..(n - x + 1) { let c = x + y; if c > n { break; }
        if gcd(x, y) != 1 || x % 3 == y % 3 { continue; }
        let p1 = 2 * x + y; let p2 = x + 2 * y; let p = if p1 % 3 == 1 { p1 } else { p2 };
        vals.push((1.0 / 3.0 - 1.0 / (3.0 * p as f64), c));
    } }
    let mut s = 1; while 3 * s <= n { if s >= 1 { vals.push((s as f64 / (3.0 * s as f64 + 1.0), 3 * s)); } s += 1; }
    // {1,2,3} appears both as Schur (x=1,y=2) and s=1: remove duplicate
    let nn = n as f64; let c3 = nn * (nn - 1.0) * (nn - 2.0) / 6.0;
    // remove the duplicate {1,2,3}: ML=1/4 twice
    let mut dup = true;
    for a in [0.05f64, 0.2, 0.5, 1.0, 2.0, 5.0] {
        let thr = 1.0 / 3.0 - a / nn;
        let mut cnt = 0u64;
        for &(m, c) in &vals { if m < thr { cnt += n / c; } }
        if dup { cnt -= (n / 3) * 1; } // subtract duplicate {1,2,3}-dilates counted twice (only if 1/4<thr)
        dup = dup; let _ = dup;
        println!("phi N={} a={}: N*count/C(N,3)={:.5}  Phi(a)={:.5}", n, a, nn * cnt as f64 / c3, phi_fn(a));
    }
}

// ---------- corner law: deficiency fraction ----------
fn msets(j: u64, u: &[u64]) -> Vec<u64> {
    // maximisers s = r/D in T with ||s u_i|| >= 1/j for all i, scanning D = 720720 (all denominators 1..16 and more)
    let d: u64 = 720720; let mut out = vec![]; // return r values
    for r in 0..d {
        let mut ok = true;
        for &x in u { let t = ((x as u128 * r as u128) % d as u128) as u64; let m = t.min(d - t); if m * j < d { ok = false; break; } }
        if ok { out.push(r); }
    }
    out
}
fn cl() {
    let sets: Vec<(u64, Vec<u64>)> = vec![
        (5, vec![1, 2, 3, 4]), (5, vec![1, 3, 4, 7]), (7, vec![1, 2, 3, 4, 5, 6]),
        (8, vec![1, 2, 3, 4, 5, 6, 7]), (8, vec![1, 2, 3, 4, 5, 7, 12]), (8, vec![1, 4, 5, 6, 7, 11, 13]),
    ];
    for (j, u) in &sets {
        let ms = msets(*j, u);
        let d = 720720u64;
        let mut inz = true; for &r in &ms { if (r * *j) % d != 0 { inz = false; } }
        let cs: Vec<u64> = ms.iter().map(|&r| r * *j / d).collect();
        println!("j={} u={:?}: |M_u|={} all in (1/j)Z: {} ; numerators c (s=c/j): {:?}", j, u, ms.len(), inz, cs);
    }
    // deficiency test, using M_u numerators
    let cases: Vec<(u64, Vec<u64>)> = vec![(5, vec![1, 2, 3, 4]), (7, vec![1, 2, 3, 4, 5, 6]), (8, vec![1, 2, 3, 4, 5, 6, 7]), (8, vec![1, 2, 3, 4, 5, 7, 12]), (8, vec![1, 4, 5, 6, 7, 11, 13])];
    // j=5 {1,3,4,7} has the same M_u as {1,2,3,4}; j=8 sets: recompute numerators individually
    let usets: Vec<(u64, Vec<u64>, Vec<u64>)> = {
        let mut v = vec![]; for (j, u) in &sets { let ms = msets(*j, u); let cs: Vec<u64> = ms.iter().map(|&r| r * *j / 720720).collect(); v.push((*j, u.clone(), cs)); } v };
    let _ = cases;
    for (j, u, cs) in &usets {
        let j = *j;
        for f in 1..=3usize {
            let amax = match f { 1 => 40, 2 => 30, _ => 10 };
            let mut line = format!("j={} u={:?} f={}: a: [P_def*(ja), (P_def - Pmain)*a^2]", j, u, f);
            for a in 1..=amax {
                let m = j * a; let mm = m as usize;
                let total = mm.pow(f as u32);
                let mut def = 0u64; let mut main = 0u64; let mut other_def = 0u64;
                let mut x = vec![0usize; f];
                for idx in 0..total {
                    let mut t = idx; for l in 0..f { x[l] = t % mm; t /= mm; }
                    let ismain = x.iter().any(|&xl| xl == 0);
                    // hit?
                    let mut hit = false;
                    'o: for &c in cs { for k in 0..a {
                        let mult = (c + j * k) as usize;
                        let mut ok = true;
                        for l in 0..f { let r = (mult * x[l]) % mm; if r < a as usize || r > ((j - 1) * a) as usize { ok = false; break; } }
                        if ok { hit = true; break 'o; }
                    } }
                    let d = !hit;
                    if d { def += 1; }
                    if ismain { main += 1; if !d { println!("  !!! main-type x not deficient: j={} f={} a={} x={:?}", j, f, a, x); } }
                    if d && !ismain { other_def += 1; }
                }
                let pdef = def as f64 / total as f64; let pmain = main as f64 / total as f64;
                let _ = pdef;
                line += &format!(" a={}:[{:.4},{:.3}]", a, pdef * (m as f64), (pdef - pmain) * (a * a) as f64);
                let _ = other_def;
            }
            println!("{}", line);
        }
    }
}
// ---------- c_n ----------
fn fk0(k: &[i64]) -> f64 {
    // density at 0 of sum k_i X_i, X uniform[0,1]; zero entries dropped; support >=2 required
    let a: Vec<f64> = k.iter().filter(|&&x| x != 0).map(|&x| x.abs() as f64).collect();
    let z: f64 = k.iter().filter(|&&x| x < 0).map(|&x| (-x) as f64).sum();
    let m = a.len(); if m < 2 { return 0.0; }
    let prod: f64 = a.iter().product(); let mut fact = 1.0; for i in 1..m { fact *= i as f64; }
    let mut s = 0.0;
    for mask in 0..(1u32 << m) { let mut t = z; let mut sg = 1.0; for i in 0..m { if mask >> i & 1 == 1 { t -= a[i]; sg = -sg; } } if t > 0.0 { s += sg * t.powi(m as i32 - 1); } }
    s / (fact * prod)
}
fn sumk(n: usize, ymax: i64) -> Vec<f64> {
    // returns cumulative sums S(Y) for Y = 1..=ymax (S(Y)=sum over |k|_1 < Y, k primitive odd-l1 mod +-)
    let mut byl = vec![0.0f64; (ymax + 2) as usize]; // byl[L] = sum over |k|_1 = L
    let mut k = vec![0i64; n];
    fn rec(pos: usize, n: usize, rem: i64, k: &mut Vec<i64>, byl: &mut Vec<f64>) {
        if pos == n {
            let l1: i64 = k.iter().map(|x| x.abs()).sum();
            if l1 < 3 || l1 % 2 == 0 { return; }
            // first nonzero positive (mod +-)
            let fnz = k.iter().find(|&&x| x != 0).unwrap(); if *fnz < 0 { return; }
            let mut g = 0u64; for &x in k.iter() { g = gcd(g, x.unsigned_abs()); } if g != 1 { return; }
            byl[l1 as usize] += fk0(k); return; }
        for x in -rem..=rem { k[pos] = x; rec(pos + 1, n, rem - x.abs(), k, byl); }
        k[pos] = 0;
    }
    rec(0, n, ymax, &mut k, &mut byl);
    let mut cum = vec![0.0; (ymax + 2) as usize]; let mut s = 0.0;
    for l in 0..=(ymax as usize) { s += byl[l]; cum[l] = s; }
    cum // cum[L] = sum over |k|_1 <= L ; S(Y) with Y not integer-odd... S(Y)=cum[ceil(Y)-1]
}
fn cn() {
    // validation: n=3 at Y in (3,5): 4.5; (5,7): 12.625
    let cum = sumk(3, 120);
    println!("n=3 validation: S(L<=3)={:.5} (expect 4.5), S(L<=5)={:.5} (expect 12.625)", cum[3], cum[5]);
    for &y in &[21i64, 41, 61, 81, 101, 121] {
        // Y is even-odd-agnostic: take Y = y (odd) so |k|_1 < Y means <= y-1 but odd only matters; use cum[y-1]
        let s = cum[(y - 1) as usize]; let c = s / ((2 * y) as f64).powi(2);
        println!("n=3 Y={} S={:.4} S/(2Y)^2 = {:.5}", y, s, c);
    }
    let cum2 = sumk(2, 400);
    println!("n=2 validation: S(L<=3)={:.5} (paper Lambda_1(2,(1/3,2/5))=1), S(L<=5)={:.5} (13/6=2.1667 on (2/5,3/7))", cum2[3], cum2[5]);
    for &y in &[101i64, 201, 401] { let s = cum2[(y - 1) as usize]; println!("n=2 Y={} S/(2Y)^1 = {:.5} (c_2=4ln2/pi^2={:.5})", y, s / (2 * y) as f64, 4.0 * 2f64.ln() / (std::f64::consts::PI.powi(2))); }
    let cum4 = sumk(4, 61);
    println!("n=4 validation: S(L<=3)={:.5} (expect 12), ", cum4[3]);
    for &y in &[21i64, 31, 41, 51, 61] { let s = cum4[(y - 1) as usize]; println!("n=4 Y={} S={:.4} S/(2Y)^3 = {:.5}", y, s, s / ((2 * y) as f64).powi(3)); }
}
// ---------- chi ----------
fn three_colourable_window(d: &[u64], len: usize, cap: u64) -> Option<bool> {
    // DFS colouring of positions 0..len with edges |i-j| in d; returns Some(true) colourable, Some(false) not, None cap hit
    let mut col = vec![9u8; len]; let mut nodes = 0u64;
    fn go(p: usize, len: usize, d: &[u64], col: &mut Vec<u8>, nodes: &mut u64, cap: u64) -> Option<bool> {
        if p == len { return Some(true); }
        *nodes += 1; if *nodes > cap { return None; }
        let mut used = [false; 3]; for &x in d { let x = x as usize; if x <= p { used[col[p - x] as usize] = true; } }
        let maxc = if p == 0 { 1 } else { 3 };
        for c in 0..maxc { if !used[c] { col[p] = c as u8; match go(p + 1, len, d, col, nodes, cap) { Some(true) => return Some(true), None => return None, _ => {} } } }
        col[p] = 9; Some(false)
    }
    go(0, len, d, &mut col, &mut nodes, cap)
}
fn chi() {
    let mut tested = 0; let mut agree = 0; let mut capped = 0;
    let mut dis = 0;
    for g in 1..=3u64 { for xp in 1..=8u64 { for yp in (xp + 1)..=14u64 {
        if gcd(xp, yp) != 1 { continue; } if xp % 3 != yp % 3 { continue; }
        let base = [g * xp, g * yp, g * (xp + yp)];
        for w in 1..=40u64 {
            if base.contains(&w) { continue; }
            let mut d = base.to_vec(); d.push(w); d.sort();
            // ML < 1/3 ?
            let mlt = !ge_third(&d);
            let pred_chi4 = w % (3 * g) == 0;
            tested += 1;
            // certify chi<=3 by a periodic colouring of period 3g*t (t=1,2), else window DFS for chi>=4
            let mut per = false; for t in 1..=2u64 { if cyc_colourable(&d, 3 * g * t) { per = true; break; } }
            let res: Option<bool> = if per { Some(true) } else { three_colourable_window(&d, 150, 30_000_000) };
            match res {
                None => { capped += 1; }
                Some(c) => { let chi4 = !c;
                    if chi4 == pred_chi4 { agree += 1; } else { dis += 1; if dis < 15 { println!("DISAGREE chi: g={} x'={} y'={} w={}: chi>=4(found)={} predicted chi>=4={} ML<1/3={}", g, xp, yp, w, chi4, pred_chi4, mlt); } }
                    if mlt != pred_chi4 { println!("ML-vs-pred mismatch g={} x'={} y'={} w={}: ML<1/3={} pred={}", g, xp, yp, w, mlt, pred_chi4); }
                }
            }
        }
    } } }
    println!("chi test (x'=y' mod 3, n=4): tested {} agree {} disagree {} capped {}", tested, agree, dis, capped);
    // controls
    println!("control {{1,3,4,7}} window-colourable with 3? {:?}", three_colourable_window(&[1, 3, 4, 7], 150, 2_000_000));
}

fn cl2(j: u64, f: usize, amax: u64) {
    let u: Vec<u64> = if j == 5 { vec![1,2,3,4] } else if j == 7 { vec![1,2,3,4,5,6] } else { vec![1,2,3,4,5,6,7] };
    let ms = msets(j, &u); let cs: Vec<u64> = ms.iter().map(|&r| r * j / 720720).collect();
    let mut line = format!("cl2 j={} f={}:", j, f);
    for a in 1..=amax {
        let m = j * a; let mm = m as usize; let total = mm.pow(f as u32);
        let (mut def, mut main) = (0u64, 0u64); let mut x = vec![0usize; f];
        for idx in 0..total {
            let mut t = idx; for l in 0..f { x[l] = t % mm; t /= mm; }
            let ismain = x.iter().any(|&xl| xl == 0);
            let mut hit = false;
            'o: for &c in &cs { for k in 0..a { let mult = (c + j * k) as usize; let mut ok = true;
                for l in 0..f { let r = (mult * x[l]) % mm; if r < a as usize || r > ((j - 1) * a) as usize { ok = false; break; } }
                if ok { hit = true; break 'o; } } }
            if !hit { def += 1; }
            if ismain { main += 1; if hit { println!("!!! main-type not deficient"); } }
        }
        line += &format!(" a={}:[excess count {} ; a^2*excess prob {:.3}]", a, def - main, ((def - main) as f64 / total as f64) * (a * a) as f64);
    }
    println!("{}", line);
}
fn cyc_colourable(d: &[u64], mm: u64) -> bool {
    if d.iter().any(|&x| x % mm == 0) { return false; }
    let mu = mm as usize; let mut col = vec![9u8; mu];
    fn go(p: usize, mu: usize, mm: u64, d: &[u64], col: &mut Vec<u8>) -> bool {
        if p == mu { return true; }
        let mut used = [false; 3];
        for q in 0..p { let diff = ((p - q) as u64) % mm; let diff2 = (mm - diff) % mm; if d.iter().any(|&x| x % mm == diff || x % mm == diff2) { used[col[q] as usize] = true; } }
        let maxc = if p == 0 { 1 } else { 3 };
        for c in 0..maxc { if !used[c] { col[p] = c as u8; if go(p + 1, mu, mm, d, col) { return true; } } }
        col[p] = 9; false
    }
    go(0, mu, mm, d, &mut col)
}


fn cnn(n: usize, ymax: i64, step: i64) {
    let cum = sumk(n, ymax);
    let mut y = step + 1; 
    while y <= ymax + 1 { let l = (y - 1).min(ymax); let s = cum[l as usize]; println!("n={} Y={} S={:.4} S/(2Y)^{} = {:.6}", n, y, s, n - 1, s / ((2 * y) as f64).powi(n as i32 - 1)); y += step; }
}

fn main() {
    let a: Vec<String> = env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("tri") => tri(a[2].parse().unwrap()),
        Some("plane") => plane(a[2].parse().unwrap(), a[3].parse().unwrap()),
        Some("phi") => phi(a[2].parse().unwrap()),
        Some("cl") => cl(),
        Some("cn") => cn(),
        Some("chi") => chi(),
        Some("cnn") => cnn(a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap()),
        Some("cl2") => cl2(a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap()),
        _ => println!("usage"),
    }
}
