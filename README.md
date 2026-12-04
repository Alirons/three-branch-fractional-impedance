# How many parameter sets give the same impedance in a three-branch fractional circuit?

*Exact recovery and ambiguity for a finite-memory Grünwald–Letnikov model*

Liangan Liu, Hongkai Wang, Yiru Zhang, and Xuequn Cheng. Correspondence: [chengxuequn@ustb.edu.cn](mailto:chengxuequn@ustb.edu.cn).

This repository accompanies the study of a series resistance, two parallel resistor–constant-phase-element branches, and a pure constant-phase element. The observation is the full noiseless discrete impedance at one known sampling interval with memory index $T=2$. The resistive branches are interchangeable. All numerical data in the repository are constructed from this model.

| Resource | Contents |
| --- | --- |
| [Paper (PDF)](manuscript/manuscript.pdf) · [LaTeX source](manuscript/manuscript.tex) | Three results, their proofs, two figures, and two tables. |
| [Data and column definitions](data/README.md) | Both projections of the ambiguous family and the half-order worked example. |
| [Verification guide](VERIFICATION.md) · [Lean entry point](ChemProofs.lean) | The proof modules and numerical checks for each result. |
| [Literature review and priority comparisons](literature/README.md) · [Citation register](literature/survey.csv) | The two reviews document 75 distinct works and identify the citation locations for the 30 used in the current paper. |

A reduced denominator of degree nine determines every component value up to the branch permutation. At degree eight with three distinct positive poles, only one exchange of negative roots can give a second realization. For a single circuit, the exponent pairs admitting that exchange form two open arcs. Fixing the exponent at the higher resistive pole already gives at most one triple consisting of the other exponent and the two normalized conductances. At every reduced degree, pairwise distinct branch denominators give a sharp upper bound of two realizations, including an example where a positive pole is shared.

## Build the manuscript

The editable manuscript is `manuscript/manuscript.tex`. On a machine with TeX Live, LuaLaTeX, latexmk, and Poppler installed, run the following from the repository root.

```sh
python3 tools/build_manuscript.py
```

The script compiles the TeX, resolves its citations, checks the PDF text and fonts reported by the log, and writes `manuscript/manuscript.pdf`. It also creates `build/latex-source.zip` with the TeX file and both vector figures. The [typesetting workflow](.github/workflows/manuscript.yml) performs the same steps on GitHub, saves the PDF, source ZIP and log as a run artifact, and updates the PDF on the default branch when the typesetting inputs are current.

## Reproduce the figures and theorems

```sh
python3 -m pip install -r requirements.txt
python3 tools/make_figures.py
python3 tools/check_data.py
python3 tools/certify_arcs.py
```

The independent interval checker uses the Python standard library. With the Lean toolchain manager [elan](https://github.com/leanprover/elan) installed, run `lake exe cache get` and `lake build` from the repository root. The exact toolchain and mathlib revision are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).
