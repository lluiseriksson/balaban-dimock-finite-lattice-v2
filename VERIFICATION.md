# Verification Ledger — ARR-2026-5FCQWZC9RM9TF9DV (Version 2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Build & Axiom Audit

- **Toolchain:** `leanprover/lean4:v4.36.0` (zero external dependencies; zero Mathlib).
- **Build command:** `lake build` (every library compiled with `-DwarningAsError=true`).
- **Axiom audit command:** `lake env lean lean/AuditAxioms.lean`.
- **Result:** `66/66` audited headline theorems across 5 modules (`SmallLargePolymerPartition`, `DiscreteCubeOscillation`, `AxialGaugeTreeCoercivity`, `PeierlsEntropyThresholds`, `SharpObstructionsAndBoundary`); `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`.
- **Axioms used:** Strictly a subset of `[propext, Classical.choice, Quot.sound]` (`nonabelian_axial_gauge_tree_fixing` depends on zero axioms).

## 2. AST-Audited Zero-Float Exact Rational/SymPy & Pytest Suite

- **Commands:** `python3 src/verify_zero_float.py` and `pytest -v -W error tests/`.
- **AST Zero-Float Guard:** `0` floating-point literals, `0` `float()`/`evalf()`/`N()` calls, `0` float-library imports across `src/verify_zero_float.py` and `tests/test_balaban_dimock_structure.py`.
- **Suites Passed:** `5/5` verification suites + `7/7` pytest tests passing with `-W error`, emitting `data/verification_summary.json`.
- **Key Exact Witnesses Confirmed:**
  - `64/64` subsets on the $2 \times 3$ block grid factorize identically over connected components for both block-multiplicative and edge-local pair interactions.
  - Exact Neumann Laplacian gaps: $\lambda_1(P_2)=2$, $\lambda_1(P_3)=1$, $\lambda_1(Q_{2,2})=\lambda_1(Q_{2,3})=2$, $\lambda_1(Q_{3,2})=1$, and exact $P_4$ rational spectral bracket $7/12 < 2 - \sqrt{2} < 10/17$ with explicit counterexample difference $-28/4913 < 0$.
  - Exact rational non-abelian $\mathrm{SU}(2)$ Pythagorean-quadruple quaternion axial-gauge tree fixing and holonomy coercivity on a $2 \times 2$ plaquette lattice.
  - Exact brute-force BFS rooted lattice-animal enumeration confirming $a_4(3) = 84 \neq 86$.
  - Exact 4D Peierls contraction $r = 512/545 < 1$ (uniform ceiling $512/33$) vs. 4D entropy breakdown at $q = 1/4$ ($N=20 \implies 5$) and $q = 1/3$.
  - Exact $\beta_{\mathrm{LF}} = 100$ lower bound $96/101 > 19/20$.

## 3. Manuscript Presentation & Branding Compliance

- Compiled from `paper.tex` + `references.bib` + 3 vector PDF figures via `pdflatex` + `bibtex`.
- Page-1 author block: `Lluis Eriksson`, `Independent Researcher, Östersund, Sweden`, `editor@airr.science`.
- Page-1 vertical left-margin AIRR archive stamp applied via `stamp_airr_pdf.py --backend pymupdf` and verified with `check_pdf_presentation.py` (`0` errors).
- Zero legacy archive identifiers across the entire repository, bundle, and extracted PDF text.
