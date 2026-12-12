# Finite-Lattice Balaban–Dimock Structural Mechanics (ARR-2026-5FCQWZC9RM9TF9DV v2)

Standalone zero-Mathlib Lean 4.36.0 formalization and AST-audited zero-float exact rational/SymPy verification suite accompanying **Version 2** of AIRR.SCIENCE Record [`ARR-2026-5FCQWZC9RM9TF9DV`](https://airr.science/papers/ARR-2026-5FCQWZC9RM9TF9DV/).

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)

## Summary of Formally Verified Results (66 Audited Headline Theorems)

All 66 headline theorems compile under Lean 4.36.0 with `-DwarningAsError=true`, `0` `sorry`, `0` `admit`, `0` `native_decide`, and axioms strictly within `[propext, Classical.choice, Quot.sound]`:

1. **`lean/SmallLargePolymerPartition.lean` (13 theorems):** Exact product-to-subset expansion $\prod_b(s_b+\ell_b)=\sum_\Omega \chi_\Omega^\ell \chi_{\Omega^c}^s$, Boolean partition of unity, orthogonality, idempotence, finite-measure sector decomposition, exact connected-component factorization for block-multiplicative weights and edge-local pair interactions, Gruber–Kunz 1-polymer recursion, alternating Mayer subgraph expansion, Bonferroni 1st/2nd-order envelopes, Balaban–Dimock $R$-operation normalization/stability, and polymer partition monotonicity.
2. **`lean/DiscreteCubeOscillation.lean` (14 theorems):** Factor-2 sharpened block-averaging oscillation bound $\max |A(x)-\bar{A}| \le \frac{d(L-1)}{2}\max|\nabla_e A|$ with exact linear-ramp attainment; exact $L^2$ path Poincaré constants $C_P(P_2)=1/2$, $C_P(P_3)=1$, exact square-root-free algebraic spectral characterization of $\lambda_1(P_4)=2-\sqrt{2}$ (bracket $7/12 < 2-\sqrt{2} < 10/17$), general-$L$ $L^2/8$ bound, dimension-independent Cartesian-product cube Poincaré tensorization, and analytic supremum-to-oscillation factor-2 bridge.
3. **`lean/AxialGaugeTreeCoercivity.lean` (14 theorems):** 2D/3D gauge invariance of plaquette curvature, 3D discrete Bianchi identity, constructive complete axial spanning-tree gauge fixing, exact plaquette-sum link reconstruction, sharp $(d-1)(L-1)$ attainment, exact 2D $\ell^2$ coercivity $m_2(m_2+1)/2$, and exact non-abelian group holonomy axial-gauge coercivity over arbitrary gauge groups $G$ (including $\mathrm{SU}(N_c)$).
4. **`lean/PeierlsEntropyThresholds.lean` (13 theorems):** Bernoulli & quadratic binomial envelopes, exact geometric polymer sums and large-cluster tails, purely algebraic rational Peierls contraction threshold, exact 4D witness ($x=32 \implies 512q<1$), exact rooted 3-site animal formula $a_d(3)=3d(2d-1)$ ($a_4(3)=84 \neq 86$, correcting v1), constructive monotone-animal injection $a_d(k+1)\ge d^k$, Klarner DFS upper envelope $(8d)^k \le ((2d)^3)^k$, and exact $\beta_{\mathrm{LF}}$ & $(M3)$ summability dichotomies.
5. **`lean/SharpObstructionsAndBoundary.lean` (12 theorems):** Abelian 2D/3D and non-abelian pure-gauge oscillation obstructions ($F_p\equiv 0$, $|A_e|=M$) plus exact axial-gauge annihilation, entropy-dominated breakdown divergence ($d q \ge 1$, $q=1/4$ in 4D), UV-vs.-IR direction-of-limit asymmetry, harmonic `F-SUM` divergence, and end-to-end finite-lattice closure syntheses.

## Scope Boundary

This work proves unconditional **finite-lattice** structural theorems and obstructions. It makes **no** unconditional four-dimensional continuum Yang–Mills, infinite-volume thermodynamic limit, or Millennium mass-gap claims, and explicitly retracts all unproved continuum/unconditional assertions from Version 1.

## Quick Verification

```bash
# 1. Lean 4.36.0 full build (-DwarningAsError=true) and 66-theorem axiom audit
lake build
lake env lean lean/AuditAxioms.lean

# 2. AST zero-float guard + exact rational/SymPy verification + pytest -W error
python3 src/verify_zero_float.py
pytest -v -W error tests/
```

## License

- Code (`lean/`, `src/`, `tests/`, `scripts/`) and `data/`: **MIT License** (`LICENSE`).
- Manuscript (`paper.pdf`, `paper.tex`, `paper.md`, `paper.txt`, `figures/*.pdf`, `references.bib`): **CC-BY-4.0** (`LICENSES/MANUSCRIPT.md`).
- Metadata: **CC0-1.0**.
