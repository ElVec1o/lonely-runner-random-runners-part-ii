# Corrections and updates to "Rates for random lonely runners" v1.0.0 (DOI 10.5281/zenodo.25606018)
These corrections to v1.0.0 accompany Part II (paper/paper.tex), referred to below as "Part II"; its numbers: Lemma 1, Theorem 3, Lemma 5, Theorem 6, Theorem 14 (root tori), Theorem 17 (three speeds), Corollary 18, Theorem 19, Theorem 20 (gap tail), Theorem 23 (n=4 corner), Theorem 24. (Version 1.1.0 of Part II adds Section 11 (corner laws: Lemma 26, Proposition 27, Theorem 28, Proposition 29) and Section 12 (four speeds below 1/4: Theorem 31, Propositions 32 and 35, Theorem 36); the numbers above are unchanged.)

**No mathematical error was found in the statements or proofs of v1.0.0 in this block.** (No re-proof of v1 was done in this block. An AI read of the v1 statements and of the proofs relied on found no defect; that is a same-family AI read, not a full referee pass on v1.) The items below are (A) places where v1 says "unexplained", "not determined" or "not proved" and Part II now gives an answer, (B) places where the hypothesis can be weakened, (C) credit and wording. Items marked [COND] must keep their condition in the replacement text.

## A. Statements that Part II resolves

**A1. Observation 3 becomes a theorem (v1: Section 1.1 "Observation 3 (computed, not proved)", and open problem (G2) last sentence).**
Part II: Theorem 17 (classification of primitive triples with ML < 1/3) and Corollary 18(a). Computer-assisted: the finite part is an exhaustive exact check (all primitive triples with largest entry <= 250: 2,148,481 triples, 0 mismatches; <= 120: 235,258, 0 sporadic).
Replacement text for Observation 3 (rename "Proposition", add status):
> For $n=3$ and $\delta\in(\frac14,\frac27)$ one has $\Lambda_2(3,\delta)=2$: the only primitive triple with $\ML<\frac27$ is $\{1,2,3\}$. This follows from the classification in Part II (Theorem 3S there): a primitive triple has $\ML<\frac13$ iff it is $\{x,y,x+y\}$ with $x\not\equiv y\ (3)$, or $\{1,2,3s\}$. The proof there combines the plane lemma with an exhaustive exact computation for largest entry at most $81$ (checked to $250$); it is computer-assisted.
Replacement for the last sentence of (G2): "For $n=3$ the constants $\Lambda_2(3,\delta)$, $\delta<\frac13$, are explicit (Part II, Corollary 18(b))."

**A2. Section 8 bullet "n=4, delta=1/3" (v1: "the limit is in the interval allowed by the formula but not determined").**
Part II: Theorem 23: N P(ML<1/3) -> 9/2 + 3 zeta(3)/pi^2 = 4.865381... (proved; n=4 only). Replacement:
> $n=4$, $\delta=\frac13$. $N\Prob=5.20,\,5.08,\,5.02,\,4.95,\,4.91$ at $N=250,\dots,4000$. The limit is $\frac92+\frac{3\zeta(3)}{\pi^2}=4.8654\ldots$ (Part II, Theorem 23); the observed values (Monte Carlo) are above it by an amount of the order of $\ln N/N$, consistent with the data.
Also G3: replace "The exact constant at 1/3 for n>=4 ..." by "The exact constant at 1/3 is known for n=4 (Part II); for n>=5 it is open in this paper's scope."  (A general-n formula for theta_A(n) was not refereed beyond n=4.)

**A3. Section 8 bullet "n=4, delta=0.30" (v1: "unexplained").** [COND]
> $n=4$, $\delta=0.30$. [keep the numbers.] Conditionally on the classification of the $2$-dimensional subtori of $\T^4$ below $\frac13$ in Yi, Gill, Kim and Bu (arXiv:2610.40694, Thm.~1.4), the value $0.30=\frac3{10}$ is a step point of $E_2$, so Theorem 1(c) does not apply at $\delta=0.30$; on $(\frac27,\frac3{10})$ the same classification gives $\Lambda_2(4,\delta)=\frac{692}{15}\approx46.13$, and the excess over this plateau at $0.30$ is a corner term (of the order of $12$ by the data, not computed). The class shares of the exact counts at $\delta=\frac{59}{200}$, $N=300$, $0.173,0.130,0.409,0.158,0.130$, agree with the predicted $0.1734,0.1301,0.4075,0.1590,0.1301$.
(The earlier statement "this is not a contradiction of Theorem 1" stays true.)

**A4. Open problem (G1) is resolved.** Part II Theorem 20 (all n >= 3): P(G>s) is between c min(1, s^{-(n-1)}/N) and C min(1, s^{-(n-1)}/N) for all 0<s<=1/6 and N>=N_0, and the limit R^{n-1} limsup/liminf P(N^{1/(n-1)}G>R) equals c_n = 2^{-(n+1)} I_n prod_{p>2}(1-p^{-n}) (c_2=0.2809, c_3=0.10052, c_4=0.02671, c_5=0.005653; I_n computed numerically). Replacement for the (G1) item:
> (G1) \emph{Uniform lower tail.} Proved in Part II (Theorem 20), with the exact tail constant $c_n$.
and in Theorem 7 (typical gap) item (iii) one may add: "$\Lambda_1(n,\frac12-s)\sim c_ns^{-(n-1)}$ with $c_n=2^{-(n+1)}I_n\prod_{p>2}(1-p^{-n})$ (Part II, Theorem 20(a)); in particular the $\asymp$ of Theorem 2(c) is an asymptotic equivalence." Remove the sentence about the tail estimate "0.095 s^{-2}/N fitted": it is a finite-s value; the constant is c_3 = 0.1005.

**A5. G3 for n=4 at 1/4 (v1: "we only have liminf >= 4").**
Part II Theorem 14(c): liminf >= 4 is the B2 case of one alcove argument; equality is [COND] on the classification of primitive 4-sets with ML<1/4 (YGKB Thm 1.1). Replacement of the G3 clause on 1/4: "The exact constant at $\frac14$ for $n=4$ equals $4$ if the classification of Yi, Gill, Kim and Bu (Thm 1.1) holds, by Part II, Theorem 14(c) and Theorem 36(a) (version 1.1.0); unconditionally only $\liminf\ge4$ is known."

**A6. Question q:j and the "refuted conjecture" bullet.**
Part II: j=6: P(ML(V_n)<1/6) is of exact order N^{-4} for n>=6 (Corollary 15, unconditional; liminf of N^4 P >= 30 at n=6, equality [COND]). For j=5,7,8 the leaves are tight line times free coordinates (isolated maximisers are not needed); the lower bound >> ln N / N^{j-1} is elementary (Part II Remark 13); the exact law is Theorem 28 of Part II (version 1.1.0), conditional on the plane classifications of Yi, Gill, Kim and Bu. Replacement for Question q:j (add after the existing text):
> For $j=6$ the order is $N^{-4}$ (Part II, Corollary 15), coming from the root torus $G_2$ and not from an arithmetic progression. For $j=5,7,8$ only $\ln N/N^{j-1}\ll\Prob(\ML(V_n)<\frac1j)\ll N^{-(j-2)}$ is known unconditionally; the lower bound uses the sets $g\{1,\dots,j-1,jm\}$ (Part II, Remark 13), and Part II, Proposition 29 gives the lower bound $\tau'\frac{n!}{j(n-j)!}\ln N/N^{j-1}$ (liminf) without any classification; under the classifications of Yi, Gill, Kim and Bu the order and the constant are exact (Part II, Theorem 28, conditional).

## B. Hypotheses that can be weakened

**B1. The LRC hypothesis in Theorem 1 and in the abstract.** Part II Lemma 1 and Theorem 3: with kappa(c) = inf{ML(U): |U| = c} in place of 1/(c+1), the staircase holds with NO assumption on LRC. LRC(<=c) is needed only to identify the step positions. Replacement for the abstract sentence "The proof assumes the Lonely Runner Conjecture for at most c speeds, so it is unconditional for c<=6":
> The proof of the statement with the thresholds $\kappa(c)=\inf\{\ML(U):\lvert U\rvert=c\}$ needs no hypothesis (Part II, Theorem 3); the Lonely Runner Conjecture for at most $c$ speeds is used only to identify $\kappa(c+1)=\frac1{c+2}$, so the statement as written is unconditional for $c\le6$.
Part II Theorem 6 (unconditional): P(ML(V)<=1/(n+1)) = O(N^{-ceil(n/2)}). Optional sentence for Section 1.

**B2. Lemma 10 (co-rank lemma).** Replace the statement by Part II Lemma 1 (min over proper W of codimension e equals kappa(e+1); equality case; kappa strictly decreasing). v1 Lemma 10 is the special case under LRC(<=e+1).

**B3. Lemma 12 / Lemma 11 (Fejer).** Optional: Part II Proposition 9 gives a Fourier-free effective version (Lipschitz lemma). Not needed for v1's statements; no correction.

**B4. Lemmas 16, 17, 19 (corners 1/3, 1/4, placements).** Optional: replaced by Part II Theorem 14(a),(b) (alcove argument, theta = 1 - |M|/J_2(h) = 3/4, 2/3, 1/2). No correction.

## C. Credit and wording (v1 Section 1.2 and Disclosure)
- Add: the values of ML on three speeds below 1/3, s/(3s+1), are Kravitz [Thm 7.2 and Thm 5.1, arXiv numbering]; the classification of the SETS is Part II Theorem 17, "consistent with, and possibly equivalent to" Chen-Chang-Huang (not opened).
- Add: Giri-Kravitz Lemma 3.3 with k-l=1 contains the min-statement of Lemma 1; Part II adds the equality case and the use of kappa.
- Add: Yi, Gill, Kim and Bu (arXiv:2610.40694) classify critical planes in R^4..R^8 (unrefereed preprint, v3); several Part II statements are conditional on them.
- Disclosure sentence "nothing is formalised in Lean" stays true for v1.0.0. For a corrected version: "Lemma 9 (as a statement on the group $\{x:k\cdot x\in\Z\}$), the criterion of Lemmas 16 and 17, the $3$-colouring argument of Corollary 5, the injectivity statement of Lemma 19 and the trivial bound $\ML(U)>\frac1{2\lvert U\rvert}$ are compiled in Lean~4 in the author's development tree (Part II, Section 11.1 (Lean status)); no clean-copy build has been run; the other statements of this paper are not formalised." And in (G5): "Part II lists which of these lemmas are compiled."
- Disclosure: "three referee passes" stays; Part II adds a fourth pass on its own material (all four same model family).
- v1 prose "the contribution is the quantitative assembly of these ingredients" is still accurate; no priority wording was found in v1 that needs removal (v1 uses "we did not find ... in these sources").

## D. Not corrected (listed so nobody assumes otherwise)
- No v1 theorem is claimed false. The v1 table rows and numbers are unchanged. The v1 Table 2 row "n=3, 1/3: 9/8" and the row n=4, 1/4: ">= 4" remain correct.
- The Lean "E_5 identity" of an earlier internal draft (an exact formula for the number of 5-sets with ML<1/5) was refuted in Lean (E5(5)=1) and is not in v1 or Part II.
