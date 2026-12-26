# Code for "Rates for random lonely runners, Part II"

Single-file Rust programs, no external crates (t3 also calls the SAT solvers `cadical` and `kissat`, which must be on PATH).
Build (release):

    rustc -O t1.rs -o t1        # t1.rs includes mlcore.rs (same folder)
    rustc -O t2.rs -o t2        # standalone
    rustc -O t3.rs -o t3        # standalone; needs pi_table.tsv in the current folder
    rustc -O ref_chk.rs -o ref_chk

All four were built from these files before archiving. `mlcore.rs` (used by t1.rs only) is the exact-integer computation of ML(V) (candidate times k/(v+v'), every numerator k, no gcd filter) with a self-test (nine control sets and 2000 random sets against a grid computation); t1 runs the self-test first and stops if it fails. t2, t3 and ref_chk contain their own exact routines (t3 and ref_chk decide colourability by a window search or SAT).

## t1.rs  (Theorem 3S finite check; plane lemma)
    t1 a     # all primitive triples a<b<c<=120 (235,258): ML<1/3 count 1,685; sporadic 0; value counts s=1..12; negative control at threshold 2/5
    t1 b     # plane lemma: 2000 random primitive k, 100,000 (k,u) tests; violations 0; maximum ratio 1.000000; negative control
`t1 a` was re-run for this archive and reproduces the numbers in the paper (sporadic 0, 235,258 triples).

## t2.rs  (gap tail constants)
    t2 i                         # I_n for n=2..5 by two Monte Carlo formulas (10^7 points each)
    t2 chk                       # formula-free window estimator of I_n, n=2..5 (2e8 pairs per (n,eps), a few minutes)
    t2 b 0.280922 0.100519 0.026711   # exact partial sums Lambda_1(n,1/2-s) for odd |k|_1 < 1/(2s); arguments are c_2, c_3, c_4 from `t2 i`

## t3.rs  (chromatic number tests)
    t3 a     # n=5: p_chi(g) against p_ML(g) for g<=10, plus direct SAT on 1062 cases (reads pi_table.tsv)
    t3 b     # chi on B2 lines {a,b,a+b,2a+b}, coprime a,b<=12, by SAT; controls {1,2,3,4} (UNSAT) and {1,3,4,7} (SAT)
`pi_table.tsv` (columns g, r, pi, error, exact) is the table of the probabilities pi_g(r) used in the comparison; it was produced by a separate program that is not part of this archive.

## ref_chk.rs  (independent checks, exact integers where it matters)
    ref_chk tri 250        # all primitive triples <=250 against the Theorem 3S classification (2,148,481 triples; 0 mismatches)
    ref_chk plane 150 14   # plane lemma on all primitive triples <=150 and all primitive relations with |k|_inf<=14 (900,978 pairs; 0 violations; ratio 1 at v=(2,4,9), k=(3,3,-2))
    ref_chk phi 12000      # N * P(ML < 1/3 - a/N) against Phi(a)
    ref_chk cl             # maximiser sets and deficiency sets for the tight sets at j=5,7,8 (Remark on corner laws)
    ref_chk cl2 j f amax   # excess of the deficiency set over {ja | x_l} for x uniform mod ja
    ref_chk cn             # finite sums defining c_n (n=2,3,4)
    ref_chk cnn n ymax step  # the same sums for a range of cutoffs, n = number of runners
    ref_chk chi            # chi >= 4 iff 3g | w, n=4 (window search)
`ref_chk tri 60` was re-run for this archive (28,876 triples, ML<1/3: 433, mismatches 0).

Memory: all runs stay under 400 MB; the largest are `t1 a` and `ref_chk tri 250` (a few minutes). `t3` writes temporary CNF files to the current folder.

## b3.c  (check of Corollary 18(c))
    cc -O2 b3.c -o b3 && ./b3     # prints B_3(N), 3N^2/16 and the difference for N = 500,...,8000 (about -0.3 N, i.e. an O(N) error); output in results/b3.out

## Outputs
`results/` holds the printed output of one run of each command above (`t1a`, `t1b`, `t2i`, `t2b`, `t2chk`, `t3a`, `t3b`, `refchk_*`, `b3`), which reproduces the numbers quoted in the paper. `t2 chk` is the formula-free window estimator of I_n, run in the background for a few minutes.

## corner_tests.rs  (version 1.1.0: corner laws at 1/5, 1/7, 1/8 and four speeds below 1/4)
    rustc -O -C overflow-checks=on corner_tests.rs -o corner_tests     # standalone; runs its self-test first
    corner_tests r1a                       # maximiser sets M_u of the six tight sets (exact enumeration of candidates); control {1,2,3,5}
    corner_tests r1b                       # lambda_1, lambda_2 of the dual lattice and the excess points (Lemma D); f=2..4 (f=2, a<=30 for j=5,7,8)
    corner_tests r1bneg                    # negative control for the previous run
    corner_tests r1c1 ; corner_tests r1c2  # direct exact ML on the leaves R u x R^f (f=1, N=3000; f=2, N=250): deficient count against killed count
    corner_tests r1cneg                    # negative control (threshold 1/5 with <=)
    corner_tests r2a X NTHREADS FILE [ctl] # all primitive quadruples with largest entry <= X and ML<1/4 against the list of Theorem 4S; writes FILE; with a 5th argument also the threshold-2/7 control
    corner_tests r2b                       # flatness plane lists (Schur and doubling), exact Lambda, critical planes, heights
    corner_tests r2c FILE                  # Psi(alpha), Sigma, N^2 P against Psi from the counts of the listed sets; FILE = the output of `r2a 250 ...`
Outputs: `results/ct_*.out` (r2a120, r2a250, r2a511 are `r2a 120 4 q120.txt ctl`, `r2a 250 4 q250.txt ctl`, `r2a 511 4 q511.txt`; r2c was run with q250.txt). Time: seconds, except r2a 511 (about 2 minutes on 4 threads). Memory: run under a 400 MB ceiling.
The outputs were regenerated from this file for version 1.1.0 and agree with the earlier run (same counts), apart from timings.
