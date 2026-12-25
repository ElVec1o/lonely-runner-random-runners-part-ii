import LRSpectrumFull.RandomRunners.Trivial
import LRSpectrumFull.RandomRunners.Hyperplane
import LRSpectrumFull.RandomRunners.Schur
import LRSpectrumFull.RandomRunners.Colour
import LRSpectrumFull.RandomRunners.Placements
import LRSpectrumFull.RandomRunners.Count5Spec

/-!
# Axiom audit of the RandomRunners modules

A checked assertion, not a printout.  For each listed module every theorem declared in it is passed to
`Lean.collectAxioms`; the file FAILS TO COMPILE if any theorem depends on an axiom other than `propext`,
`Classical.choice`, `Quot.sound` (in particular `sorryAx`, or `Lean.ofReduceBool` from a `native_decide`).  The
`#print axioms` lines print the main theorems for the log.

Run (after the modules are built), from the `lean/` directory:
`lake env lean LRSpectrumFull/RandomRunners/Audit.lean`
-/

open Lean Elab Command

namespace RandomRunnersAudit

def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

def auditModule (m : Name) : CoreM String := do
  let env ← getEnv
  let some idx := env.header.moduleNames.findIdx? (· == m)
    | throwError "module {m} is not imported"
  let md := env.header.moduleData[idx]!
  let mut cnt := 0
  for n in md.constNames do
    if let some ci := env.find? n then
      if ci.isTheorem then
        cnt := cnt + 1
        let ax ← collectAxioms n
        for a in ax do
          unless standard.contains a do
            throwError "AXIOM AUDIT FAILED: {n} depends on {a}"
  return s!"{m}: {cnt} theorems checked, only standard axioms"

end RandomRunnersAudit

#eval show CoreM Unit from do
  let mods : List Name := [`LRSpectrumFull.RandomRunners.Trivial,
    `LRSpectrumFull.RandomRunners.Hyperplane, `LRSpectrumFull.RandomRunners.Schur,
    `LRSpectrumFull.RandomRunners.Colour, `LRSpectrumFull.RandomRunners.Placements,
    `LRSpectrumFull.RandomRunners.Count5Spec]
  for m in mods do
    IO.println (← RandomRunnersAudit.auditModule m)

-- (a) the strict trivial bound
#print axioms RandomRunners.lonely_of_trimmed_bound
#print axioms RandomRunners.lonely_above_inv_two_card
#print axioms RandomRunners.ML_gt_inv_two_card
#print axioms RandomRunners.exists_ML_gt
#print axioms RandomRunners.card_one_sharp
-- (b) the hyperplane value
#print axioms RandomRunners.hyp_upper_odd
#print axioms RandomRunners.hyp_lower_odd
#print axioms RandomRunners.hyp_odd
#print axioms RandomRunners.hyp_even
#print axioms RandomRunners.half_sub_eq
#print axioms RandomRunners.lonely_le_hyp
#print axioms RandomRunners.isML_le_hyp
-- (c) Theorem D, three speeds
#print axioms RandomRunners.schur_le_third
#print axioms RandomRunners.schur_cong
#print axioms RandomRunners.schur_core
#print axioms RandomRunners.schur_upper_P1
#print axioms RandomRunners.schur_P1
#print axioms RandomRunners.schur_P2
#print axioms RandomRunners.schur_value
#print axioms RandomRunners.schur_lt_third_iff
#print axioms RandomRunners.schur_le_third_ML
-- (d) distance graphs and colourings
#print axioms RandomRunners.no_three_colouring
#print axioms RandomRunners.schur_not_colorable_three
#print axioms RandomRunners.schur_not_colorable_two
#print axioms RandomRunners.colorable_of_good_time
#print axioms RandomRunners.colorable_of_lonely
#print axioms RandomRunners.schur_colorable_four
#print axioms RandomRunners.schur_colorable_three
#print axioms RandomRunners.schur_chromatic
#print axioms RandomRunners.schur_chromaticNumber
-- (f) Lemma 19
#print axioms RandomRunners.roles_core
#print axioms RandomRunners.W_subset_eq
#print axioms RandomRunners.placements_distinct
#print axioms RandomRunners.placements_injective
-- (e) five-speed count: checks and the refutation of the internal report I identity
#print axioms RandomRunners.E5_five
#print axioms RandomRunners.opusI_identity_false
#print axioms RandomRunners.formula5_five
#print axioms RandomRunners.found5_family_members
