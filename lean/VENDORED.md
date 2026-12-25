# Origin of the modules

The library `LRSpectrumFull` of this repository has 26 modules.  They are of three kinds.

## 1. Copied byte for byte from the public archive repository

`https://github.com/ElVec1o/lonely-runner-np-complete`, tag `v1.4.3`, directory `lean/LRSpectrumFull/` (version DOI 10.5281/zenodo.25602685).
Apache-2.0 as in the archive.  The file `VENDORED.sha256` lists the hashes in `sha256sum` format; the workflow checks them.

| Module | Lines | SHA-256 |
|---|---|---|
| `LRSpectrumFull/LonelyNP.lean` | 2149 | `7d975d6f8caa64f2ea8eaef06b784d813744c89a1d3b8317345459a943d355c3` |
| `LRSpectrumFull/LonelyNPWindow.lean` | 306 | `4212bb24e62d68d516fec5cca080090cadccbc95ff99a5f98c8fda1067d89703` |
| `LRSpectrumFull/LonelyNPSearch2.lean` | 443 | `db61f834a741ad2382f1aa32c1fc6f0f133cd858a983f43ff100c9dce690a7a2` |

## 2. Copied from the development tree (not in any public repository)

These files are the compiled versions of the author's development tree, with comment-only edits (internal file names and
instructions removed; the code lines are identical, checked by comparing the sources with comments stripped).
`MaxLoneliness` and `NearestInteger` also exist in the public repository `seven-speeds-lean`, with the same code lines and shorter
comments.  `Sext6.Gen5.*` and `Sext6.Gap.*` are not in any public repository.

| Module | Lines |
|---|---|
| `LRSpectrumFull/Sext6/Gen5/Check.lean` | 560 |
| `LRSpectrumFull/Sext6/Gen5/Lemmas.lean` | 112 |
| `LRSpectrumFull/Sext6/Gen5/Rplus.lean` | 76 |
| `LRSpectrumFull/Sext6/Gen5/Flag.lean` | 153 |
| `LRSpectrumFull/Sext6/Gen5/Gram.lean` | 72 |
| `LRSpectrumFull/Sext6/Gen5/Link.lean` | 237 |
| `LRSpectrumFull/Sext6/Gen5/Sound.lean` | 622 |
| `LRSpectrumFull/Sext6/Gen5/Rep5.lean` | 523 |
| `LRSpectrumFull/Sext6/Gen5/Alive.lean` | 331 |
| `LRSpectrumFull/Sext6/Gen5/Plane.lean` | 94 |
| `LRSpectrumFull/Sext6/Gen5/Sym.lean` | 161 |
| `LRSpectrumFull/Sext6/Gen5/CritExc.lean` | 256 |

## 3. The modules of the sets `RandomRunners` and `NewLaws`

7 modules in `LRSpectrumFull/RandomRunners/` (1412 lines) and the modules `Basic` (168 lines), `RootTori` (208), `RootToriCounts` (69) of `LRSpectrumFull/NewLaws/`, same treatment as kind 2.  `NewLaws/Audit.lean` (60 lines) is new: an axiom audit of those three modules, modelled on `RandomRunners/Audit.lean`.  The library is the union of the dependency closures of the two sets; `LonelyNP`, `LonelyNPWindow` are shared.

Names stay as in the development tree (module path `LRSpectrumFull....`) because `lake` resolves imports through the library name.
