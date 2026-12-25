// t3.rs -- part A (pchi_g vs pML_g, n=5 Schur+2) and part B (chi on B2 lines). SAT via cadical/kissat on files written here.
use std::collections::BTreeMap;
use std::io::Write;
use std::process::Command;
const LOG: &str = "./";  // scratch directory for CNF files (current directory)
fn gcd(a: i64, b: i64) -> i64 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
/// returns (status 10 sat / 20 unsat / 0 unknown, model: colour of each vertex (first true), for sat)
fn run_sat(solver: &str, nv: usize, ncol: usize, clauses: &Vec<Vec<i32>>, tag: &str) -> (i32, Vec<usize>) {
    let path = format!("{}cnf_{}.cnf", LOG, tag);
    { let mut f = std::io::BufWriter::new(std::fs::File::create(&path).unwrap());
      writeln!(f, "p cnf {} {}", nv * ncol, clauses.len()).unwrap();
      for c in clauses { for l in c { write!(f, "{} ", l).unwrap(); } writeln!(f, "0").unwrap(); } }
    let out = if solver == "cadical" { Command::new("cadical").args(["-q", "-t", "600", &path]).output().unwrap() }
              else { Command::new("kissat").args(["-q", "--time=600", &path]).output().unwrap() };
    let _ = std::fs::remove_file(&path);
    let txt = String::from_utf8_lossy(&out.stdout);
    let code = out.status.code().unwrap_or(-1);
    let mut col = vec![usize::MAX; nv];
    if code == 10 {
        for line in txt.lines() { if let Some(r) = line.strip_prefix("v ") { for t in r.split_whitespace() { let x: i32 = t.parse().unwrap(); if x > 0 { let i = (x as usize - 1) / ncol; let c = (x as usize - 1) % ncol; if col[i] == usize::MAX { col[i] = c; } } } } }
        assert!(col.iter().all(|&c| c != usize::MAX), "model incomplete");
    }
    (if code == 10 || code == 20 { code } else { 0 }, col)
}
/// clauses for colouring vertices with ncol colours; edges list (u,v); vertex 0 fixed to colour 0
fn col_clauses(nv: usize, ncol: usize, edges: &Vec<(usize, usize)>) -> Vec<Vec<i32>> {
    let v = |i: usize, c: usize| (i * ncol + c + 1) as i32;
    let mut cl = vec![];
    for i in 0..nv { cl.push((0..ncol).map(|c| v(i, c)).collect()); }
    cl.push(vec![v(0, 0)]);
    for &(a, b) in edges { for c in 0..ncol { cl.push(vec![-v(a, c), -v(b, c)]); } }
    cl
}
fn window_colourable(solver: &str, speeds: &[usize], len: usize, ncol: usize, tag: &str) -> (i32, Vec<usize>) {
    let mut edges = vec![]; for i in 0..len { for &d in speeds { if i + d < len { edges.push((i, i + d)); } } }
    run_sat(solver, len, ncol, &col_clauses(len, ncol, &edges), tag)
}
// ---------- part A ----------
fn solvable(g: usize, w: [usize; 2]) -> bool {
    let mut cons: Vec<(usize, usize, i32)> = vec![];
    for j in 0..2 { let q = (w[j] / g) as i32; let rho = w[j] % g;
        for r in 0..g { let rp = (r + rho) % g; let kap = if r + rho >= g { 1 } else { 0 }; let d = (q + kap).rem_euclid(3);
            if rp == r { if d == 0 { return false; } } else { cons.push((r, rp, d)); } } }
    let mut a = vec![0i32; g];
    fn dfs(r: usize, g: usize, a: &mut Vec<i32>, cons: &Vec<(usize, usize, i32)>) -> bool {
        if r == g { return true; }
        for c in 0..3 { a[r] = c;
            if cons.iter().all(|&(x, y, d)| if x.max(y) != r { true } else { (a[x] - a[y]).rem_euclid(3) != d }) && dfs(r + 1, g, a, cons) { return true; } }
        false
    }
    dfs(0, g, &mut a, &cons)   // a[0] = 0 forced by colour-shift symmetry? first loop tries 0,1,2 for r=0; harmless
}
fn ml_lt_third(g: usize, w: [usize; 2]) -> bool {   // for every k in Z/g some j: || (1/3+k) w_j / g || < 1/3
    let m3 = 3 * g;
    (0..g).all(|k| (0..2).any(|j| { let m = ((1 + 3 * k) * w[j]) % m3; m.min(m3 - m) < g }))
}
fn job_a() {
    // pi_table column r=2
    let txt = std::fs::read_to_string("pi_table.tsv").unwrap();
    let mut pit: BTreeMap<usize, f64> = BTreeMap::new();
    for l in txt.lines().skip(1) { let f: Vec<&str> = l.split('\t').collect(); if f[1] == "2" { pit.insert(f[0].parse().unwrap(), f[2].parse().unwrap()); } }
    println!("PART A  g | (3g)^2 | #unsolvable | pchi_g | #ML<1/3 | pML_g | pi_table(r=2) | agree | pchi<=pML | equal");
    let mut sum_chi = 0.0; let mut sum_ml = 0.0; let mut direct_mismatch = 0; let mut direct_n = 0; let mut direct_unk = 0;
    for g in 1..=10usize {
        let m3 = 3 * g; let tot = m3 * m3; let (mut nu, mut nm, mut nsubset_viol) = (0usize, 0usize, 0usize);
        for w1 in 0..m3 { for w2 in 0..m3 {
            let sol = solvable(g, [w1, w2]); let mlb = ml_lt_third(g, [w1, w2]);
            if !sol { nu += 1; } if mlb { nm += 1; }
            if !sol && !mlb { nsubset_viol += 1; }       // UNSOLVABLE but ML >= 1/3  would violate pchi-set subset ML-set
            if g <= 6 || (w1 * m3 + w2) % 11 == 0 {
                let (x, y) = (g, 4 * g); let mut sp = vec![x, y, x + y, w1 + 30 * g, w2 + 30 * g]; sp.sort(); sp.dedup();
                let len = 40 * *sp.last().unwrap();
                let (st, _) = window_colourable("cadical", &sp, len, 3, "a");
                direct_n += 1;
                if st == 0 { direct_unk += 1; }
                else if (st == 10) != sol { direct_mismatch += 1; println!("DIRECT MISMATCH g={} w=({},{}) finite_solvable={} window_status={}", g, w1, w2, sol, st); }
            }
        } }
        let pchi = nu as f64 / tot as f64; let pml = nm as f64 / tot as f64;
        sum_chi += pchi * 6.0 / (std::f64::consts::PI.powi(2) * (g * g) as f64);
        sum_ml += pml * 6.0 / (std::f64::consts::PI.powi(2) * (g * g) as f64);
        println!("{}\t{}\t{}\t{:.9}\t{}\t{:.9}\t{:.9}\t{}\t{}\t{}  (set-containment violations: {}; exact fractions {}/{} , {}/{})", g, tot, nu, pchi, nm, pml, pit[&g],
            (pml - pit[&g]).abs() < 1e-8, pchi <= pml + 1e-15, (nu == nm), nsubset_viol, nu, tot, nm, tot);
    }
    println!("direct SAT check (all pairs g<=6, every 11th pair for g=7..10): {} cases, {} mismatches, {} unknown", direct_n, direct_mismatch, direct_unk);
    let tail = 6.0 / (std::f64::consts::PI.powi(2)) * 0.1 / 4.0;   // sum_{g>10} 1/g^2 < 1/10
    let th_chi = 0.75 + 0.25 * sum_chi; let th_ml = 0.75 + 0.25 * sum_ml;
    println!("theta_chi(5) truncated g<=10 (lo) = {:.6}; hi = lo + tail bound {:.6} = {:.6}", th_chi, tail, th_chi + tail);
    println!("theta from pML truncated g<=10 (lo) = {:.6}  (theta_lo(g<=400)=0.868810, theta_est 0.868812)", th_ml);
    println!("15*theta_chi(5) in [{:.4}, {:.4}] ; 15*theta_ML trunc = {:.4} vs 15*theta_A(5)=13.032 ; gap 15*(th_ML-th_chi) = {:.6}", 15.0 * th_chi, 15.0 * (th_chi + tail), 15.0 * th_ml, 15.0 * (th_ml - th_chi));
}
// ---------- part B ----------
fn check_periodic(d: &[usize], col: &Vec<usize>) -> bool {
    let p = col.len();
    (0..2000usize).all(|m| d.iter().all(|&x| col[m % p] != col[(m + x) % p]))
}
fn job_b() {
    println!("controls:");
    let c = |m: usize| (m % 2) + 2 * ((m / 4) % 2);
    println!("  {{1,3,4,7}} explicit period-8 colouring c(m)=(m mod 2)+2(floor(m/4) mod 2) valid on 0..2000: {}", (0..2000usize).all(|m| [1usize, 3, 4, 7].iter().all(|&d| c(m) != c(m + d))));
    let (s, _) = window_colourable("cadical", &[1, 2, 3, 4], 60 * 4 + 1, 4, "ctl"); println!("  {{1,2,3,4}} window 4-col status (20=UNSAT expected): {}", s);
    let (s, _) = window_colourable("kissat", &[1, 2, 3, 4], 60 * 4 + 1, 4, "ctl"); println!("  {{1,2,3,4}} kissat (20 expected): {}", s);
    let (s, _) = window_colourable("cadical", &[1, 3, 4, 7], 60 * 7 + 1, 4, "ctl"); println!("  {{1,3,4,7}} window 4-col status (10=SAT expected): {}", s);
    println!("\na\tb\tD\tclass(a%4,b%4)\t#even\twindow_status\tkissat_conf\tperiod_found\tperiod_verified");
    let mut classes: BTreeMap<(usize, usize), (usize, usize, usize, usize, usize)> = BTreeMap::new(); // n, unsat, sat_periodic, sat_unresolved, unknown
    let mut pred_viol = 0; let mut unsat_list = vec![]; let mut kissat_disagree = 0;
    for a in 1..=12usize { for b in 1..=12usize {
        if gcd(a as i64, b as i64) != 1 || a == b { continue; }
        let mut d = vec![a, b, a + b, 2 * a + b]; d.sort(); d.dedup(); assert!(d.len() == 4);
        let maxd = *d.last().unwrap(); let len = 60 * maxd + 1;
        let (st, _) = window_colourable("cadical", &d, len, 4, "b");
        let neven = d.iter().filter(|x| **x % 2 == 0).count();
        let cls = (a % 4, b % 4); let e = classes.entry(cls).or_insert((0, 0, 0, 0, 0)); e.0 += 1;
        let (mut kc, mut pf, mut pv) = (String::from("-"), String::from("-"), String::from("-"));
        if st == 20 {
            e.1 += 1; unsat_list.push((a, b));
            let (k, _) = window_colourable("kissat", &d, len, 4, "b"); kc = format!("{}", k); if k != 20 { kssat_flag(&mut kissat_disagree); }
            if neven == 1 { pred_viol += 1; println!("PREDICTION VIOLATION: exactly one even element but UNSAT: ({},{})", a, b); }
        } else if st == 10 {
            let mut found = false;
            for p in 1..=8 * maxd {
                if d.iter().any(|&x| x % p == 0) { continue; }
                let mut edges = vec![]; for i in 0..p { for &x in &d { edges.push((i, (i + x) % p)); } }
                let (s2, col) = run_sat("cadical", p, 4, &col_clauses(p, 4, &edges), "p");
                if s2 == 10 { pf = format!("{}", p); pv = format!("{}", check_periodic(&d, &col)); found = true; break; }
            }
            if found { e.2 += 1; } else { e.3 += 1; }
        } else { e.4 += 1; }
        println!("{}\t{}\t{:?}\t({},{})\t{}\t{}\t{}\t{}\t{}", a, b, d, a % 4, b % 4, neven, st, kc, pf, pv);
    } }
    println!("\nclass (a%4,b%4) | #lines | chi>=5 certified (window UNSAT) | 4-col periodic found | SAT-but-no-period<=8maxD | unknown | #even in D");
    for (cls, e) in &classes { println!("({},{})\t{}\t{}\t{}\t{}\t{}", cls.0, cls.1, e.0, e.1, e.2, e.3, e.4); }
    println!("UNSAT list (chi=5 certified): {:?}", unsat_list);
    println!("prediction violations (exactly one even element yet UNSAT): {}; kissat disagreements on UNSAT cases: {}", pred_viol, kissat_disagree);
}
fn kssat_flag(c: &mut i32) { *c += 1; }
fn main() { let a: Vec<String> = std::env::args().collect(); match a.get(1).map(|s| s.as_str()) { Some("a") => job_a(), Some("b") => job_b(), _ => eprintln!("usage: t3 a|b") } }
