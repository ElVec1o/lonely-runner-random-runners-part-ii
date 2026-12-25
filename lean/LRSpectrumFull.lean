/-!
Root module of the Lean project of this repository.  It imports the audit modules of `LRSpectrumFull/RandomRunners/` and of
`LRSpectrumFull/NewLaws/`, which import all modules of the two sets; the continuous-integration workflow builds the 26 modules one
by one instead (`scripts/ci/build.sh`).
-/
import LRSpectrumFull.RandomRunners.Audit
import LRSpectrumFull.NewLaws.Audit
