import LRSpectrumFull.NewLaws.Basic
import LRSpectrumFull.NewLaws.RootTori
import LRSpectrumFull.NewLaws.RootToriCounts

/-!
# Axiom audit of the NewLaws modules of this repository

A checked assertion, not a printout.  For each listed module every theorem declared in it is passed to
`Lean.collectAxioms`; the file FAILS TO COMPILE if any theorem depends on an axiom other than `propext`,
`Classical.choice`, `Quot.sound` (in particular `sorryAx`, or `Lean.ofReduceBool` from a `native_decide`).  The
`#print axioms` lines print the main theorems for the log.

Run (after the modules are built), from the `lean/` directory:
`lake env lean LRSpectrumFull/NewLaws/Audit.lean`
-/

open Lean Elab Command

namespace NewLawsAudit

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

end NewLawsAudit

#eval show CoreM Unit from do
  let mods : List Name := [`LRSpectrumFull.NewLaws.Basic, `LRSpectrumFull.NewLaws.RootTori,
    `LRSpectrumFull.NewLaws.RootToriCounts]
  for m in mods do
    IO.println (← NewLawsAudit.auditModule m)

#print axioms LRSpectrumFull.NewLaws.lonely_of_grid
#print axioms LRSpectrumFull.NewLaws.lonely_of_int_grid
#print axioms LRSpectrumFull.NewLaws.deficient_iff
#print axioms LRSpectrumFull.NewLaws.b2_superlevel
#print axioms LRSpectrumFull.NewLaws.b2_lonely_iff
#print axioms LRSpectrumFull.NewLaws.g2_superlevel
#print axioms LRSpectrumFull.NewLaws.g2_lonely_iff
#print axioms LRSpectrumFull.NewLaws.RootCounts.J2_values
#print axioms LRSpectrumFull.NewLaws.RootCounts.good_A2
#print axioms LRSpectrumFull.NewLaws.RootCounts.good_B2
#print axioms LRSpectrumFull.NewLaws.RootCounts.good_G2
#print axioms LRSpectrumFull.NewLaws.RootCounts.deficient_counts
#print axioms LRSpectrumFull.NewLaws.RootCounts.M_sizes
#print axioms LRSpectrumFull.NewLaws.RootCounts.K_constants
