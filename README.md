# Rates for random lonely runners, Part II: exact co-rank, rank reduction, root tori, three speeds and the gap tail

Author: Vico Bonfioli (GitHub: ElVec1o). Version 1.0.0 (2026-12-25). Not peer reviewed; no human expert has read this paper.
Licence: code Apache-2.0, paper and text CC-BY-4.0 (see `LICENSE.md`).

**Lean check: passed.** A clean build of the Lean files on GitHub Actions (run 51849988097, https://github.com/ElVec1o/lonely-runner-random-runners-part-ii/actions/runs/51849988097, 2026-12-25, about 8 minutes) built the 26 modules one target at a time with no error, and `#print axioms` of the audited theorems printed only `propext`, `Classical.choice` and `Quot.sound` (or no axiom). The paper states the same.

## What this is

A paper of 18 pages, `paper/paper.pdf` (source `paper/paper.tex`), sequel to "Rates for random lonely runners" (Part I, version 1.0.0,
DOI 10.5281/zenodo.25606018, concept DOI 10.5281/zenodo.25606017). With the Rust and C programs and outputs of its exact tests in `code/`,
corrections to Part I in `v1_note/CORRECTIONS.md`, and a Lean 4 project in `lean/`.

## What the paper proves

1. The co-rank lemma in exact form with its equality case, and the minimum kappa(c) of ML over c-sets strictly decreasing, without the Lonely
   Runner Conjecture; hence the staircase of Part I is unconditional with steps at kappa(c); and every set of n speeds with ML <= 1/(n+1) lies on
   one of finitely many rational subspaces of dimension at most floor(n/2).
2. A Lipschitz lemma, an effective finiteness statement and a sharp plane lemma for n = 3.
3. Root tori A_2, B_2, G_2: maximisers, deficient proportions 3/4, 2/3, 1/2, the order N^{-4} of P(ML < 1/6), and liminf constants 9/8, 4, 30.
4. The primitive triples with ML < 1/3 are the Schur triples {x,y,x+y} with x not congruent to y mod 3 and the triples {1,2,3s} (computer-assisted),
   the exact constants Lambda_2(3, delta), and a scaling law at 1/3.
5. The exact constant c_n of the tail of the typical gap, uniformly.
6. Limits at every delta (parts i and iii), and for n = 4 the limit 9/2 + 3 zeta(3)/pi^2 of N P(ML < 1/3) and of N P(chi >= 4).

## What it does not prove (conditional, open, not formalised)

- Rank reduction (Theorem 11) is conditional on the plane hypothesis PH(c), available for c = 3, 5, 6 only through the unrefereed preprint of
  Yi, Gill, Kim and Bu (arXiv:2610.40694, v3) and, for six speeds, Cordella (arXiv:2609.03444).
- Equality in Theorem 14(c) for B_2 and G_2 is conditional on a classification hypothesis C_h; its theorem numbers in the preprints were not re-verified.
- Theorem 22(ii) is conditional on the existence of the deficiency density. The corner laws at 1/5, 1/7, 1/8 (Remark 13) are **not** a theorem here; the missing step is named in the paper.
- The chromatic constant for n >= 5 and the exact limit law are open. Nothing here bears on the Lonely Runner Conjecture beyond Theorem 6, an ineffective statement on the dimension of the set of potential counterexamples.
- Lean covers only the statements listed in `lean/README.md` and Section 11.1 of the paper; everything else is not formalised. The proofs are AI-produced and re-derived by AI passes of the same model family.

## Structure

- `paper/` : `paper.tex`, `paper.pdf` (18 pages); the bibliography is inside `paper.tex`.
- `code/` : Rust programs (standard library only, exact integer arithmetic; `t3` also calls the SAT solvers `cadical` and `kissat`), `b3.c`, their outputs in `code/results/`, and `code/README.md` with the commands.
- `v1_note/CORRECTIONS.md` : corrections and updates to Part I.
- `lean/` : one Lake project, 26 modules, 8012 lines (`lean/README.md`, `lean/VENDORED.md`).
- `.github/workflows/ci.yml` : the build of the Lean files (started by hand, `workflow_dispatch`); `scripts/ci/` : the scripts it calls.
- `LICENSE.md`, `CITATION.cff`, `.zenodo.json`, `CHANGES.txt`, `SHA256SUMS`.

## AI assistance

The statements, proofs, programs and text were produced by Anthropic's Claude models under the direction of the author, Vico Bonfioli, who takes
responsibility for the paper. No AI system is an author. The paper has not been peer reviewed and no human expert has read it. The arguments
were checked by AI referee passes of the same model family as the authoring assistants; these are not independent of the authors' models and
are not a substitute for human review. The Lean files were written and checked with AI assistance and are not human-reviewed.

## How to rebuild

- Paper: `cd paper && latexmk -pdf paper.tex`.
- Code: for example `cd code && rustc -O t1.rs -o t1 && ./t1 a`; commands for every output file are in `code/README.md`. Memory: below 400 MB.
- Lean: see `lean/README.md`. The workflow `.github/workflows/ci.yml` (started by hand from the Actions tab) does: SHA-256 check, source scan,
  `lake exe cache get`, the 26 modules one `lake build` target at a time, then `#print axioms` of 52 key theorems; it fails on `sorryAx`, on any
  axiom other than `propext`, `Classical.choice`, `Quot.sound`, and on `sorry`, `native_decide` or an added axiom in the sources.
- Integrity: `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS`) from the repository root.

## Citation

See `CITATION.cff`. Related: Part I (DOI 10.5281/zenodo.25606018; concept 10.5281/zenodo.25606017); archive "Deciding loneliness is NP-complete" (concept DOI 10.5281/zenodo.25525017). The version DOI of this repository is added after the release.
