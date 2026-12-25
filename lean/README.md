# Lean sources

Lean `leanprover/lean4:v4.30.0`, Mathlib `v4.30.0` (pinned in `lake-manifest.json`).  26 modules, 8012 lines.
The root module `LRSpectrumFull.lean` imports `LRSpectrumFull.RandomRunners.Audit` and `LRSpectrumFull.NewLaws.Audit`, which import
the modules of the two sets.  One Lake project holds both sets and their vendored dependency closure (the union of the closures of
the two sets, see `VENDORED.md`).
Build one target at a time (as `scripts/ci/build.sh` does): `lake build LRSpectrumFull.<Module>`; never a bare `lake build` on a small machine.

**Status: Lean check pending.** A continuous-integration build of the Lean files is being run; the result will be recorded in a follow-up version.

## The two sets

* `LRSpectrumFull/RandomRunners/` (7 modules, 1412 lines): `Trivial`, `Hyperplane`, `Schur`, `Colour`, `Placements`, `Count5Spec`, `Audit`.
* `LRSpectrumFull/NewLaws/` (4 modules, 505 lines): `Basic`, `RootTori`, `RootToriCounts`, and `Audit`, which audits the three others.
  Only the modules needed for the root-torus statements of the paper are shipped; other modules of the set are not part of this repository.
* Vendored: three archive modules (`LonelyNP`, `LonelyNPWindow`, `LonelyNPSearch2`) and the twelve modules `Sext6/Gen5/*` imported by `Count5Spec`.

## Statements used by the paper (Section 11.1, Lean status)

| Paper | Lean names |
|---|---|
| Lemma 5 (`ML(U) > 1/(2|U|)`) | `ML_gt_inv_two_card`, `card_one_sharp` (`RandomRunners/Trivial`) |
| Part I (H): hyperplane value | `hyp_odd`, `hyp_even`, `isML_le_hyp` (`RandomRunners/Hyperplane`) |
| Theorem 17, Step 1 | `schur_value`, `schur_lt_third_iff` (`RandomRunners/Schur`) |
| Theorem 24, Part I Cor. 5 | `no_three_colouring`, `schur_not_colorable_three`, `schur_colorable_three`, `schur_chromaticNumber`, `colorable_of_lonely` (`RandomRunners/Colour`) |
| Part I Lemma 19 | `placements_injective` (`RandomRunners/Placements`) |
| Theorem 14(b), `B_2`, `G_2` | `b2_lonely_iff`, `g2_lonely_iff` (`NewLaws/RootTori`) |
| Theorem 14 residue counts and constants | `J2_values`, `good_A2`, `good_B2`, `good_G2`, `deficient_counts`, `K_constants` (`NewLaws/RootToriCounts`) |

Not formalised: the passage from residue classes to densities, the identification of the group `{x : k.x in Z}` with the subtorus `T_{k^perp}`,
and everything else in the paper.  `Count5Spec` (the five-speed count `E5` and the refutation of a closed formula proposed in an earlier
draft) is not used by the paper.

## Sources and edits

The modules other than the three archive modules are the compiled files of the author's development tree with comment-only edits
(the code lines are identical; checked by comparing the sources with comments stripped).  The only file that did not exist in the
development tree is `NewLaws/Audit.lean` (an audit of the three shipped `NewLaws` modules, written from the audit module of the full set).
The workflow audits the union of the key theorems (`scripts/ci/Axioms.lean`: 38 from `RandomRunners`, 14 from `NewLaws`).
Written and checked with AI assistance (Claude models); not human-reviewed.
