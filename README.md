# Structural identifiability at a single sampling interval for a three-branch fractional impedance model with Grünwald–Letnikov memory index two

Liangan Liu, Hongkai Wang, Yiru Zhang, and Xuequn Cheng. Correspondence: [chengxuequn@ustb.edu.cn](mailto:chengxuequn@ustb.edu.cn).

This repository accompanies the study of a series resistance, two parallel resistor–constant-phase-element branches, and a pure constant-phase element. The observation is the full noiseless discrete impedance at one known sampling interval with memory index $T=2$. The resistive branches are interchangeable. All numerical data in the repository are constructed from this model.

| Resource | Contents |
| --- | --- |
| [Paper (PDF)](manuscript/manuscript.pdf) · [LaTeX source](manuscript/manuscript.tex) | Three results, their proofs, five figures, and two tables. |
| [Data and column definitions](data/README.md) | Both projections of the ambiguous family and the half-order worked example. |
| [Verification guide](VERIFICATION.md) · [Lean entry point](ChemProofs.lean) | The proof modules and numerical checks for each result. |
| [Priority audit](literature/priority-audit.md) · [Work and citation register](literature/work-audit.csv) | The original 77-work register and 17 subsequent comparisons, with the locations of all 29 manuscript references. |

When the reduced denominator has degree nine, the complete impedance uniquely determines every component value up to interchange of the resistive branches. At degree eight with three distinct positive poles, only one exchange of negative roots can give a second realization. For a single circuit, the exponent pairs admitting that exchange form two open arcs. Fixing the exponent at the higher resistive pole already gives at most one triple consisting of the other exponent and the two normalized conductances. At every reduced degree, pairwise distinct branch denominators give a sharp upper bound of two realizations, including an example where a positive pole is shared.

## Lean verification from the physical model

The [ChemRxiv v1 release](https://github.com/Alirons/three-branch-fractional-impedance/releases/tag/v1.0-chemrxiv) preserves the published manuscript and its original code. This branch contains the revised manuscript and the complete Lean development. Its mathematical proofs are unchanged from the [verified proof snapshot](https://github.com/Alirons/three-branch-fractional-impedance/tree/2c0c7a9a8e0d84612a5e4b34e00d8bcaf7d27f60).

**All mathematical claims in this paper have been formally verified end to end in Lean 4.**

This statement covers the authors’ own mathematical assertions for the stated models, including intermediate results in the proofs and appendices, the continuous-frequency comparison and the numerical bounds printed in the text, tables and captions. It excludes reports of prior work, physical interpretations, software execution and plot rendering. The [statement review](CLAIMS.md) identifies each assertion or calculation and its Lean evidence. The [passage index](VERIFICATION.md#manuscript-claim-index) pins both the manuscript and the review by digest. Lean checks the proofs. The match between the prose and the formal statements rests on mathematical review.

For a single circuit, [the weight test](ChemProofs/CPEPrescribedCircuit.lean) uses the original components and root allocation to decide whether an inequivalent realization exists. The [cancellation witness](ChemProofs/CPEPhysicalCancellation.lean) gives two exhaustive physical realizations sharing the same reduced observation, one with a cancelled simple pole.

Start with [the observable trace predicate](ChemProofs/CPETraceRecovery.lean) and [uniqueness of the reduced record](ChemProofs/CPECanonical.lean). The [global optimum](ChemProofs/CPEGlobalOptimum.lean) states the maximum of two for arbitrary positive baseline and sampling interval under the distinct-denominator assumption. The [physical classification](ChemProofs/CPEEndToEnd.lean) tests octic ambiguity and counts all possible fits. The [paired arc](ChemProofs/CPEPairedArc.lean) and [single-circuit arcs](ChemProofs/CPEPhysicalArcs.lean) use the same real interval certificates. The [continuous-frequency comparison](ChemProofs/CPEContinuous.lean) has a separate proof for the principal-power model.

[One exact half-order witness](ChemProofs/CPECalibratedExamples.lean) connects Table 2, the degree-eight response in Figure 4, the degree-seven response in Figure 5 and the unique fit after changing one weight. Lean verifies all 20 rounded table entries, the labeled response values and the equality of the two responses on the unit circle. The [Appendix A decision](ChemProofs/CPEOcticDecision.lean) connects isolated real roots to the feasible physical conductances. Its exact-real definitions use a noncomputable representation of isolated roots. [The half-order eliminant](ChemProofs/CPEHalfAlgebraicity.lean) certifies that the root used for the table is algebraic over the rationals starting with only the higher exponent fixed at one half.

The verification job checks the transitive axiom dependencies of every theorem declaration in the project modules and prints individual reports for the named results. The [guide](VERIFICATION.md) separates the mathematical guarantees from the independent Python calculations and rendering.

## Build the manuscript

The editable manuscript is `manuscript/manuscript.tex`. On a machine with TeX Live, LuaLaTeX, latexmk, and Poppler installed, run the following from the repository root.

```sh
python3 tools/build_manuscript.py
```

The script compiles the TeX, resolves its citations, checks the PDF text and fonts reported by the log, and writes `manuscript/manuscript.pdf`. It also creates `build/latex-source.zip` with the TeX file and all five vector figures. The [typesetting workflow](.github/workflows/manuscript.yml) performs the same steps on GitHub, saves the PDF, source ZIP and log as a run artifact, and updates the PDF on the default branch when the typesetting inputs are current.

## Reproduce the figures, numerical checks, and Lean proofs

From the repository root, install the pinned packages and run the same checks as the [verification workflow](.github/workflows/verify.yml). The commands use Python 3 with assertions enabled. On Windows, use `python` in place of `python3`. The `-O` option disables the assertions used by the checkers.

```sh
python3 -m pip install -r requirements.txt
python3 -B tools/check_data.py
python3 -B tools/check_cpe_coprime_identification.py
python3 -B tools/check_cpe_two_cancellations.py
python3 -B tools/check_cpe_cancellation_ambiguity.py
python3 -B tools/check_cpe_octic.py
python3 -B tools/certify_arcs.py
python3 -B tools/check_cpe_octic_family.py
python3 -B tools/check_cpe_octic_distribution.py
python3 -B tools/make_cpe_octic_cover.py
git diff --exit-code -- ChemProofs/CPEOcticCoverData.lean "ChemProofs/CPEOcticCoverPart*.lean" ChemProofs/CPEOcticGlobalChecks.lean
python3 -B tools/make_figures.py
```

For the repeatability check, run the figure generator a second time in the same environment. In the reference checkout, `git diff --exit-code -- data/ manuscript/figures/` checks the resulting files against the archived outputs. The CI job also hashes the two CSVs and all ten figures after the first run and checks those hashes after the second.

The handwritten Lean modules give the model, theorems and certificate checker. The cover generator writes the integer subdivisions to `CPEOcticCoverData.lean`, the eight `CPEOcticCoverPart*.lean` files and `CPEOcticGlobalChecks.lean`. The independent interval checker in `tools/certify_arcs.py` uses only the Python standard library. The figure generator writes the two model-derived CSV files, five vector PDFs used by the manuscript, and their PNG previews. The literature register is maintained separately.

With [elan](https://github.com/leanprover/elan) installed, run the following commands from the same directory. [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json) pin Lean and mathlib, respectively.

```sh
lake exe cache get
lake build
lake env lean ChemProofs.lean > .lake/build/axioms.log
python3 tools/audit_axioms.py .lake/build/axioms.log
```
