# Minimizing Non-Associativity

**When you minimize raw squared non-associativity on symmetric 3-tensors, what fails to collapse to classical diagonal axes?**

> **How this started:** This came out of an exploratory, AI-assisted session combining Python experiments with Lean 4 around a basic question in representation: when we encode systems in continuous vector spaces, when does a coupled algebraic rule stop factoring back into independent scalar switches?
>
> Symmetric matrices (two-way interactions) always diagonalize into independent modes; three-way interactions don't. Reducing the question to a single polynomial on symmetric 3-tensors surfaced a sharp lower bound, formalized here in Lean 4, and a dimensional shift at dimension 45, where Euclidean Jordan algebras (the matrix algebras underlying quantum observables and Wishart statistics) lock into locally stable basins.
>
> *Scope:* Results below are separated into kernel-checked Lean 4 proofs, short analytic derivations, numerical sweeps, open conjectures, and negative tests (including a bilinear-MLP probe), with Fox (`arXiv:2211.01073`) noted as the closest prior work.

This repository collects the Lean 4 formalization, matrix-free Hessian scripts, saved JSON datasets, figures, and technical writeup ([POST.md](POST.md)) behind a variational study of the two-parameter quadratic curvature energy on the unit sphere $`S(\mathrm{Sym}^3(\mathbb{R}^m))`$ ($`\lVert T\rVert_F = 1`$):

```math
\mathcal{L}_{\alpha,\gamma}(T) = \tfrac{1}{2}\lVert W\rVert_F^2 + \alpha\,\lVert \mathrm{Ric}_0\rVert_F^2 + \gamma\,\bigl(\lVert h\rVert^2 - \lVert T\rVert_F^2\bigr)^2.
```

At $`\alpha_{\mathrm{std}} = \frac{2}{m-2}`$ and $`\gamma_{\mathrm{std}} = \frac{1}{m(m-1)}`$, this equals the basis-free squared commutator energy

```math
\mathcal{L}(T) = \sum_{a < b} \lVert [M_a, M_b]\rVert_F^2, \qquad (M_a)_{bc} = T_{abc},
```

whose global zeros are orthogonally decomposable (**ODECO**) commutative associative algebras ($`e_i \star e_j = \delta_{ij} e_i`$). On any regular exponential family with Amari–Chentsov skewness tensor $C$ normalized to $`\lVert C\rVert_g = 1`$, $`\mathcal{L}(C) = 8\,\lVert R_{\text{Fisher}}\rVert_F^2`$ is proportional to the Fisher–Rao Kretschmann scalar and $`S_{\text{Fisher}} = \frac{1}{4}(1 - \lVert h\rVert^2)`$.

Read the full narrative (including the wrong intuitions, the bug that created a fake cutoff, and the two short exact proofs) in **[POST.md](POST.md)**.

---

## Status of Claims

| Claim | Status | Where |
|---|---|---|
| Global Weyl–Ricci–scalar splitting of $`\mathcal{L}(T)`$ for $`m \ge 3`$ and exact $m = 2$ identity/bounds | **Proved in Lean 4** (zero `sorry`, standard axioms) | `lean/Statement.lean` (`main_weyl_ricci_scalar`, `main_dim_two_identity_and_bounds`) |
| Sharp harmonic lower bound $`\mathcal{L}(T) \ge \frac{1}{m(m-1)}\lVert T\rVert_F^4`$, attained *iff* $T$ is a centered regular $m$-simplex cubic, plus Lorentzian constant-curvature twin | **Proved in Lean 4** (zero `sorry`, standard axioms) | `lean/Statement.lean` (`main_harmonic_bounds`, `main_simplex_attainment`, `main_harmonic_rigidity`, `main_lorentzian_twin`) |
| Every literal, **undeformed** simple Euclidean Jordan / Wishart algebra (`Spin`, `Sym(n, ℝ)`, `Herm(n, ℂ)`, `Herm(n, ℍ)`, `J₃(𝕆)`) is a critical point of $`\mathcal{L}_\star = \mathcal{L} + \frac{1}{2m(m-1)}(\lVert h\rVert^2 - \lVert T\rVert_F^2)^2`$ ($`\gamma_\star = \frac{3}{2}\gamma_{\mathrm{std}}`$), with $`\mathcal{L}_\star(\hat{T}_J) = \frac{\beta n(m-1)}{8m\lVert T_J\rVert_F^2}`$ | **Short analytic proof** + verified to `\|g_R\| ≤ 2.4e-16` on all 21 tested cases | `POST.md` (Appendix A), `algebra_phases/verify_jordan.py`, `data/jordan_exact_results.json` |
| Highest-weight trace-free Hessian eigenvalue $`\lambda_{[6]}(T) = \frac{\beta c^2}{2}(n - 4 - 4/\beta)`$ is independent of $`(a, b, \alpha, \gamma)`$ on every trace-deformed $`J_n(\mathbb{F}_\beta)`$, proving instability for $`n < 4 + 4/\beta`$ and marginality at $`n_\star(\beta) = 4 + 4/\beta`$ | **Short analytic proof** + matched to `≤ 9.5e-14` on all 21 tested cases | `POST.md` (Appendix B), `algebra_phases/verify_jordan.py`, `algebra_phases/alpha_bifurcation.py` |
| Strict Morse–Bott local minima at undeformed `Sym(9, 10, ℝ)` (`m = 45, 55`), `Herm(7, ℂ)` (`m = 49`), and `Herm(6, ℍ)` (`m = 66`) under $`\mathcal{L}_\star`$ (refuting global benignness of $`\mathcal{L}`$ for ODECO at $`m \ge 45`$) | **Verified numerically** (full ambient `eigsh`, orbit projected); all-$`n`$ positivity of higher `Aut(J)` irreps not yet proved symbolically | `algebra_phases/verify_jordan.py`, `data/jordan_exact_results.json` |
| Large-$`n`$ trace-deformed saddle-node fold $`\alpha_c / \alpha_{\mathrm{std}} \to g_m / (2 g_m + 3)`$, $`h_c^2 \to 1 + 3/(2 g_m)`$ across $`\mathbb{R}, \mathbb{C}, \mathbb{H}`$ (with a non-`[6]` ambient mode turning negative slightly before the fold on `Sym(9, ℝ)`) | **Observed from exact reduced polynomial** ($`n = 2000`$, matches within `5e-4`) + ambient `Sym(9, ℝ)` Hessian check | `algebra_phases/alpha_bifurcation.py`, `data/alpha_bifurcation_results.json` |
| No non-Jordan, non-classical local minima found (Matsuo/Ising slices $n=8..11$ snap to `O(n−1)` Jordan; `Triang T(n)` remains a saddle through `n = 17`, `m = 120`, `D = 295,240`; `20/20` `T(11..15)` escapes and `98/98` random/biased starts $m=8..64$ reach ODECO) | **Open conjecture** backed by finite-dimensional sweep | `algebra_phases/probe_triang.py`, `algebra_phases/random_basins.py`, `data/triang_*.json`, `data/random_basins.json` |
| Standard `AdamW`-trained tiny bilinear MLPs spontaneously form Jordan algebras on group multiplication, or Weyl-flat regular simplices under ReLU superposition | **Falsified** (though unconstrained ReLU superposition displays an abrupt non-symmetric flip right at $N = m + 1$) | `bilinear_mlp/`, `data/bilinear_*.json` |

*Novelty note:* The closest published work found in a literature search is Daniel J. F. Fox, *Sectional nonassociativity of metrized algebras* (`arXiv:2211.01073`, *Ann. Mat. Pura Appl.* 203, 499–532, 2024). A line-by-line audit of that paper has not yet been completed, so novelty of the curvature splitting and simplex floor is not formally claimed here.

---

## Figures

| | |
|---|---|
| ![JNW stability threshold and Matsuo barrier](figures/01_jnw_stability.png) | ![Triang T(n) ambient mode crossing](figures/02_triang_mode_crossing.png) |
| ![Alpha bifurcation and Sym(9) basin radius](figures/03_alpha_phase_diagram.png) | ![Bilinear MLP falsification](figures/04_bilinear_mlp_falsification.png) |

---

## Repository Layout

```text
├── POST.md                    # Narrative writeup + exact derivation appendices
├── README.md                  # This overview
├── pyproject.toml             # Python dependencies (numpy, scipy, matplotlib; optional torch)
├── lean/                      # Lean 4 (v4.36.0) + Mathlib formalization (harmonic-cubic-curv)
│   ├── Statement.lean         # Six auditable top-level theorems
│   ├── Audit.lean             # `#print axioms` audit script
│   └── HarmonicCubic/         # Definitions, Weyl splitting, and regular-simplex rigidity proofs
├── algebra_phases/
│   ├── core.py                # Energy/gradient (bug-fixed coeff_rs), FastSphereHessian, algebra constructors
│   ├── verify_jordan.py       # All 21 JNW algebras under L_*, dense small spectra, Matsuo M_η(S_10) curve
│   ├── alpha_bifurcation.py   # Reduced (a, b, c) energy, universal fold curve, Sym(9) ambient scan & basin radius
│   ├── probe_candidates.py    # 8-dim S_n-invariant Matsuo slice on J(n, 2) + SRG Norton/Griess algebras
│   ├── probe_triang.py        # Triang T(n) = R·1 ⊕ [n−2, 2] ambient eigenvalues and escape flows
│   └── random_basins.py       # Unbiased and trace-biased random L-BFGS-B sweeps
├── bilinear_mlp/              # PyTorch bilinear MLP curvature-probe experiments (negative result + ReLU flip)
├── scripts/
│   └── make_figures.py        # Regenerates all 4 PNGs in figures/ directly from data/*.json
└── data/                      # Saved JSON datasets backing every table and figure
```

---

## Reproducing

Requires [`uv`](https://docs.astral.sh/uv/) (Python 3.11+) for the numerical scripts and figures, and [`elan`](https://github.com/leanprover/elan) for the Lean 4 proofs.

```bash
# 1. Core self-test, all 21 undeformed JNW algebras under L_*, and Matsuo M_η(S_10) (~10s)
uv run python -m algebra_phases.verify_jordan

# 2. Reduced (a, b, c) cross-check, universal α fold curve, Sym(9) ambient scan, and basin radius (~45s)
uv run python -m algebra_phases.alpha_bifurcation --with-basins

# 3. Triang T(n) upper branch (fast low-n range ~3s; pass --ns 12 13 14 15 16 17 --flows for full ~11m run)
uv run python -m algebra_phases.probe_triang --ns 7 8 9 10 11

# 4. 8-dim S_n-invariant Matsuo/Ising slice + SRG Norton algebras (omit --quick for full sweep)
uv run python -m algebra_phases.probe_candidates --quick

# 5. Random-start L-BFGS-B sweep (add --trace-mix 0.35 for h²-biased starts)
uv run python -m algebra_phases.random_basins --ms 8 15 25 36 45 50 --seeds 4

# 6. Regenerate all figures from data/*.json
uv run python scripts/make_figures.py

# 7. Verify the Lean 4 proofs and print axioms (downloads Mathlib v4.36.0 cache on first build)
cd lean && lake build && lake env lean Audit.lean
```

*(Note: `bilinear_mlp/` scripts require PyTorch: `uv run --extra mlp python bilinear_mlp/controls.py`.)*

## License

MIT (see [LICENSE](LICENSE)).
