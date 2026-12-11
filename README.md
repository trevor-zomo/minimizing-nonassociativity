# Minimizing Non-Associativity

**When you minimize raw squared non-associativity on symmetric 3-tensors, what fails to collapse to classical diagonal axes?**

> **How this started:** This came out of an exploratory, AI-assisted session combining Python experiments with Lean 4 around a basic question in representation: when we encode systems in continuous vector spaces, when does a coupled algebraic rule stop factoring back into independent scalar switches?
>
> Symmetric matrices (two-way interactions) always diagonalize into independent modes; three-way interactions don't. Reducing the question to a single polynomial on symmetric 3-tensors surfaced a sharp lower bound, formalized here in Lean 4, a dimensional shift starting at dimension 45 under the standard energy where Euclidean Jordan algebras lock into locally stable basins, and (via conformal invariance of the Weyl tensor) a second family of symmetry-broken, near-unitized traceless Jordan minima starting at dimension 44 at low traceless-Ricci weight and dimensions 48, 54, 63, and 65 under the standard energy.
>
> *Scope:* Results below are separated into kernel-checked Lean 4 proofs, short analytic derivations, numerical sweeps, refuted and revised conjectures, and negative tests (including a bilinear-MLP probe), with Fox (`arXiv:2004.12343v2` and `arXiv:2211.01073v4`) noted as the closest prior work.

This repository collects the Lean 4 formalization, matrix-free Hessian scripts, saved JSON datasets, figures, and technical writeup ([POST.md](POST.md)) behind a variational study of the two-parameter quadratic curvature energy on the unit sphere $`S(\mathrm{Sym}^3(\mathbb{R}^m))`$ ($`\lVert T\rVert_F = 1`$, $`m \ge 3`$):

```math
\mathcal{L}_{\alpha,\gamma}(T) = \tfrac{1}{2}\lVert W\rVert_F^2 + \alpha\,\lVert \mathrm{Ric}_0\rVert_F^2 + \gamma\,\bigl(\lVert h\rVert^2 - \lVert T\rVert_F^2\bigr)^2.
```

At $`\alpha_{\mathrm{std}} = \frac{2}{m-2}`$ and $`\gamma_{\mathrm{std}} = \frac{1}{m(m-1)}`$, this equals the basis-free squared commutator energy

```math
\mathcal{L}(T) = \sum_{a < b} \lVert [M_a, M_b]\rVert_F^2, \qquad (M_a)_{bc} = T_{abc},
```

whose global zeros are orthogonally decomposable (**ODECO**) commutative associative algebras ($`e_i \star e_j = \lambda_i \delta_{ij} e_i`$ with $`\sum_i \lambda_i^2 = 1`$). On any regular exponential family with Fisher metric $g$ and Amari-Chentsov skewness tensor $C$, worked in a $g$-orthonormal frame, $`\mathcal{L}(C) = 8\,\lVert R_{\mathrm{Fisher}}\rVert_F^2`$ is proportional to the Fisher-Rao Kretschmann scalar; normalized to $`\lVert C\rVert_g = 1`$, the Fisher-Rao scalar curvature is $`S_{\mathrm{Fisher}} = \frac{1}{4}(1 - \lVert h\rVert_g^2)`$.

Read the full narrative (including the wrong scalar-penalty guess, the `coeff_rs` bug that created a fake cutoff, the four short derivations, the traceless Jordan counterexamples that refuted our first two conjectures, and the bilinear-MLP negative result) in **[POST.md](POST.md)**.

---

## Status of Claims

| Claim | Status | Where |
|---|---|---|
| Global Weyl-Ricci-scalar splitting of $`\mathcal{L}(T)`$ for $`m \ge 3`$ and $`m = 2`$ identity and bounds ($`\frac{1}{2}\lVert T\rVert_F^4`$ overall; $`\frac{1}{18}\lVert T\rVert_F^4`$ when $`\lVert h\rVert^2 \ge \lVert T\rVert_F^2`$) | **Proved in Lean 4** (zero `sorry`, standard axioms) | `lean/Statement.lean` (`main_weyl_ricci_scalar`, `main_dim_two_identity_and_bounds`) |
| Sharp harmonic lower bound $`\mathcal{L}(T) \ge \frac{1}{m(m-1)}\lVert T\rVert_F^4`$, attained *iff* $T$ is a centered regular $m$-simplex cubic (lifting to ODECO on $`\mathbb{R}^{m+1}`$ via `HarmonicCubic.liftTensor_comm_zero`), plus Lorentzian constant-curvature twin | **Proved in Lean 4** (zero `sorry`, standard axioms) | `lean/Statement.lean` (`main_harmonic_bounds`, `main_simplex_attainment`, `main_harmonic_rigidity`, `main_lorentzian_twin`) |
| Every literal, **undeformed** simple Euclidean Jordan algebra (`Spin(d)` for any $`d \ge 2`$, `Sym(n, ℝ)`, `Herm(n, ℂ)`, `Herm(n, ℍ)`, `J₃(𝕆)`) is a critical point of $`\mathcal{L}_\star = \mathcal{L} + \frac{1}{2m(m-1)}(\lVert h\rVert^2 - \lVert T\rVert_F^2)^2`$ ($`\gamma_\star = \frac{3}{2}\gamma_{\mathrm{std}}`$), with $`\mathcal{L}_\star(\hat{T}_J) = \frac{\beta n(m-1)}{8m\lVert T_J\rVert_F^2}`$ (unique $`(\alpha_\star, \gamma_\star)`$ for $`n \ge 3`$; `Spin(d)` is critical along $`\gamma/\gamma_{\mathrm{std}} = \frac{3}{2}\alpha/\alpha_{\mathrm{std}}`$) | **Short analytic proof** + verified to $`\lVert g_R\rVert \le 2.4 \times 10^{-16}`$ on 23 algebras (plus 15 spin-ray checks) | `POST.md` (Appendix A), `algebra_phases/verify_jordan.py`, `data/jordan_exact_results.json` |
| For rank $`n \ge 3`$, the highest-weight trace-free Hessian eigenvector gives $`\lambda_{\mathrm{hw}}(T) = \frac{\beta c^2}{2}(n - 4 - 4/\beta)`$ independent of $`(a, b, \alpha, \gamma)`$ on every trace-deformed $`J_n(\mathbb{F}_\beta)`$, proving instability for $`n < 4 + 4/\beta`$ and a zero normal eigenvalue (precluding strict Morse-Bott local minimality) at $`n_\star(\beta) = 4 + 4/\beta`$. For $`n = 2`$ (`Spin(d)`, $`\beta = d - 1 \ge 1`$), $`\lambda_{\min}\lVert T_J\rVert_F^2 = -(\alpha/\alpha_{\mathrm{std}})(\beta + 2)`$ along its critical ray | **Short analytic proof** + matched to $`\le 10^{-11}`$ on all 23 algebras and 15 spin-ray checks | `POST.md` (Appendix B), `algebra_phases/verify_jordan.py`, `algebra_phases/alpha_bifurcation.py` |
| Strict Morse-Bott local minima at undeformed `Sym(9, 10, ℝ)` (`m = 45, 55`), `Herm(7, ℂ)` (`m = 49`), and `Herm(6, ℍ)` (`m = 66`) under $`\mathcal{L}_\star`$; trace-deformed `Sym(9, ℝ)` (`m = 45`) and balanced direct sum $`2 \cdot \mathrm{Sym}(9, \mathbb{R})^{\mathrm{def}}`$ (`m = 90`) are strict local minima of standard $`\mathcal{L}`$ (refuting global benignness of $`\mathcal{L}`$ for ODECO starting at `m = 45`) | **Verified numerically** (full ambient `eigsh` and exact cross-block reduction); all-$`n`$ positivity of higher `Aut(J)` irreps not yet proved symbolically | `algebra_phases/verify_jordan.py`, `algebra_phases/alpha_bifurcation.py`, `data/jordan_exact_results.json`, `data/alpha_bifurcation_results.json` |
| Large-$`n`$ trace-deformed pitchfork/fold limit $`\alpha_c / \alpha_{\mathrm{std}} \to g_m / (2 g_m + 3)`$, $`h_c^2 \to 1 + 3/(2 g_m)`$ across $`\mathbb{R}, \mathbb{C}, \mathbb{H}`$ (with a non-$`[6]`$ ambient mode turning negative slightly before the fold on `Sym(9, ℝ)`) | **Asymptotic analytic derivation** + cross-checked at $`n = 2000`$ and ambient `Sym(9, ℝ)` Hessian sweep | `POST.md` (Appendix C), `algebra_phases/alpha_bifurcation.py`, `data/alpha_bifurcation_results.json` |
| Conformal Weyl shift invariance $`W(T + 3\sigma\,\mathrm{sym}_3(w \otimes I)) = W(T)`$ ($`m \ge 3`$, trivially $`W = 0`$ at $m = 3$), exact harmonic projection $`W(T_\circ) = W(T)`$, 1D convex $`\alpha = 0`$ lift $`\mathcal{L}_{0,\gamma}(T(u, w)) = W_0 u^2 + \gamma k^2(u - u_0)^2`$ with strict unique minimum $`u_\star(\gamma)`$ ($`\lVert h_\star\rVert^2 > 1`$, non-vacuous $`W_0 > 0`$ for $`m \ge 4`$), general and harmonic-Einstein $`\mathrm{Ric}_0`$ shift laws, sharp global minimum $`-(n - 2)/\sqrt{n(n - 1)}`$ of $`\sum \lambda_i^3`$ over traceless unit vectors in $`\mathbb{R}^n`$ ($`n \ge 3`$, equality iff rank-1 spike), and non-criticality of the unit-normalized Fox conformal extension $`n \to n + 1`$ (`arXiv:2004.12343v2`, Lemma `confextensionlemma`) along its unit harmonic great circle for every $`(\alpha, \gamma)`$ whenever $`W(T_0) \neq 0`$ | **Proved in Lean 4** (zero `sorry`, standard axioms; Jordan spectral theorem, Peirce saddle Hessian for $`2 \le k \le n - 2`$, and ambient $`S^{m-1}`$ topological lift remain short analytic steps in Appendix D) + verified numerically to $`3.64 \times 10^{-15}`$ (Weyl) and $`7.21 \times 10^{-16}`$ ($`\mathrm{Ric}_0`$) | `lean/Statement.lean` (`main_conformal_curv_and_weyl`, `main_weyl_eq_harmonicPart`, `main_alpha_zero_conformal_lift`, `main_ricci0_shift_law`, `main_rank_one_spike_minimizer`, `main_fox_conformal_extension_noncritical`), `lean/HarmonicCubic/ConformalDefs.lean`, `lean/HarmonicCubic/Conformal.lean`, `POST.md` (Appendix D), `algebra_phases/traceless_conformal.py` |
| Symmetry-broken traceless Jordan minima $`J_n(\mathbb{F}_\beta)_0^{\mathrm{def}}`$: strict Morse-Bott local minima at low $`\alpha > 0`$ starting at `Sym₀(9, ℝ)` (`m = 44`), `Herm₀(7, ℂ)` (`m = 48`), `Herm₀(6, ℍ)` (`m = 65`) (refuting global low-$`\alpha`$ benignness), and under **standard $`\mathcal{L}`$** at `Herm₀(7, ℂ)` (`m = 48`), `Sym₀(10, ℝ)` (`m = 54`), `Herm₀(8, ℂ)` (`m = 63`), and `Herm₀(6, ℍ)` (`m = 65`), plus under **$`\mathcal{L}_\star`$** at `m = 48, 54, 65` (refuting unital-EJA uniqueness under both $`\mathcal{L}`$ and $`\mathcal{L}_\star`$; secondary $`(n - 2, 2)`$ splits remain saddles at `m = 54, 65`) | **Verified numerically** (full ambient `eigsh`, single-direction L-BFGS-B geodesic kick checks, and high-$`\alpha, \gamma`$ check at `m = 54`) | `POST.md` (Section 5), `algebra_phases/traceless_conformal.py`, `data/traceless_conformal_results.json` |
| Step-controlled 5D cusp closure merging left conformal-lift and right near-unitized folds past $`n_{\mathrm{cusp}}(g_m)`$ ($`\mathbb{R}`$: `41 → 20`, `23` at `g_m = 1`; $`\mathbb{C}`$: `30 → 15`, `17` at `g_m = 1`) into a non-harmonic near-Ricci-flat limit ($`R \approx 0, W \neq 0`$ at $`\alpha, g_m = 10^4`$) | **5D reduced-slice continuation** (cross-checked to $`1.69 \times 10^{-14}`$); full off-slice ambient stability at $`n \ge n_{\mathrm{cusp}}`$ (`m ≥ 209, 224`) and exact asymptotic cusp law remain open | `POST.md` (Section 5), `algebra_phases/traceless_conformal.py`, `data/traceless_conformal_results.json` |
| No non-Jordan-origin, non-classical local minima found (8D $`S_n`$-invariant BFGS sweep for $`n = 8..10`$ recovers only deformed `Sym(n−1, ℝ)`; 13 SRG Norton tests are saddles or vanishing; `Triang T(n)` remains a saddle through `n = 17`, `m = 120`, `D = 295,240`; `20/20` leading-mode `T(11..15)` escapes and `50/50` saved random/trace-biased starts reach ODECO) | **Open question** backed by finite-dimensional sweep | `algebra_phases/probe_candidates.py`, `algebra_phases/probe_triang.py`, `algebra_phases/random_basins.py`, `data/*.json` |
| Standard `AdamW`-trained tiny bilinear MLPs spontaneously form Jordan algebras on group multiplication, or Weyl-flat regular simplices under ReLU superposition | **Negative numerical test** (pure NumPy; see caveats in `POST.md` Section 7) | `bilinear_mlp/`, `data/bilinear_*.json` |

*Prior art note:* The curvature tensor and splitting sit on standard foundations: Singer and Thorpe (1969) for the algebraic Weyl-Ricci-scalar decomposition, Amari and Nagaoka for Fisher-Rao curvature of exponential families, Faraut and Korányi for simple Euclidean Jordan algebras and symmetric cones, Boralevi, Draisma, Horobeț, and Robeva (2017) for the ODECO variety cut out by $`[M_a, M_b] = 0`$, Hall, Rehren, and Shpectorov (2015) for Matsuo algebras, and Vladimir Tkachev and Daniel J. F. Fox on metrized commutative nonassociative algebras. Comparing directly against the full arXiv LaTeX sources of Fox's two closest papers clarifies the overlap precisely: **`arXiv:2004.12343v2`** (*Commutative algebras with nondegenerate invariant trace form and trace-free multiplication endomorphisms*) already introduces the Ricci form $`\rho = \mathrm{tr}\,L(xy) - \mathrm{tr}(L(x)L(y))`$ (our $`R = M_h - G`$), exact (harmonic) and Killing-Einstein algebras, the trace-free conformal nonassociativity tensor $`\omega_{ijkl}`$ (our $W$), intrinsic unitalization, simplicial rigidity for exact real algebras with positive-definite Killing form that are projectively associative (Theorem `confassclassificationtheorem`, directly anticipating the algebraic core of `main_harmonic_rigidity` and `liftTensor_comm_zero` in `lean/`), and a dimension-raising conformal extension $`n \to n + 1`$ (Lemma `confextensionlemma`, distinct from our same-dimension shift in Appendix D); **`arXiv:2211.01073v4`** (*Sectional nonassociativity of metrized algebras*, *Ann. Mat. Pura Appl.* 203, 2024) develops curvature symmetries (`Lemma 4.2`), pointwise sectional nonassociativity and the Norton inequality, the 3D constant-curvature family $`\mathscr{U}_\epsilon`$ (`Example 5.6`, whose $`\epsilon = 0`$ case rescales our `m = 3` Lorentzian twin), and sharp sectional bounds $`0 \le \mathscr{K} \le n/2`$ on $`\mathrm{Herm}(n, \mathbb{F})`$ over real Hurwitz algebras (`Theorem 6.3`). Neither source studies the spherical variational functionals $`\mathcal{L}`$ / $`\mathcal{L}_{\alpha,\gamma}`$, critical points under $`\mathcal{L}_\star`$, the Hessian mode $`\lambda_{[6]}`$ / `m = 45` threshold, same-dimension conformal shift lifts $`J_n(\mathbb{F}_\beta)_0^{\mathrm{def}}`$, or 5D cusp closure. Related Fox papers (`arXiv:1905.00071`, `arXiv:1901.04012`, `arXiv:2410.14267`, `arXiv:2606.27496`, `arXiv:2610.11800`) were checked via search summaries only, so standalone identities such as $`W(T + 3\sigma\,\mathrm{sym}_3(w \otimes I)) = W(T)`$ are not audited against those texts or affine/information-geometry monographs.

---

## Figures

| | |
|---|---|
| ![JNW stability threshold and Matsuo barrier](figures/01_jnw_stability.png) | ![Triang T(n) ambient mode crossing](figures/02_triang_mode_crossing.png) |
| ![Alpha bifurcation and Sym(9) basin radius](figures/03_alpha_phase_diagram.png) | ![Bilinear MLP negative test](figures/04_bilinear_mlp_falsification.png) |

![Traceless Jordan minima under standard L and 5D cusp closure](figures/05_conformal_cusp_and_traceless.png)

---

## Repository Layout

```text
├── POST.md                    # Narrative writeup + derivation appendices A, B, C, and D
├── README.md                  # This overview
├── pyproject.toml             # Python dependencies (numpy, scipy, matplotlib)
├── lean/                      # Lean 4 (v4.36.0) + Mathlib formalization (harmonic-cubic-curv)
│   ├── Statement.lean         # Twelve auditable top-level theorems (6 base + 6 Appendix D)
│   ├── Audit.lean             # `#print axioms` audit script plus non-vacuity and ablation witnesses
│   └── HarmonicCubic/         # Defs, WeylIdentity, SimplexRigidity, ConformalDefs, and Conformal proofs
├── algebra_phases/
│   ├── core.py                # Energy/gradient (fixed coeff_rs), FastSphereHessian, algebra constructors
│   ├── verify_jordan.py       # 23 JNW algebras under L_*, Spin(d) ray, 2*Sym(9)^def check, dense spectra, M_η(S_10)
│   ├── alpha_bifurcation.py   # Reduced (a, b, c) energy, large-n fold curve, Sym(9) ambient scan & basin radius
│   ├── probe_candidates.py    # 8-dim S_n-invariant BFGS sweep on J(n, 2) + 13 SRG Norton/Griess algebras
│   ├── probe_triang.py        # Triang T(n) = R·1 ⊕ [n−2, 2] ambient eigenvalues and leading-mode escape flows
│   ├── random_basins.py       # Unbiased and trace-biased random L-BFGS-B sweeps
│   └── traceless_conformal.py # Conformal Weyl invariance, J_n(F_beta)_0^def ambient spectra, and 5D cusp curves
├── bilinear_mlp/              # Pure-NumPy bilinear MLP curvature-probe experiments (hand-rolled AdamW)
├── scripts/
│   └── make_figures.py        # Regenerates all 5 PNGs in figures/ directly from data/*.json
└── data/                      # Saved JSON datasets backing every table and figure
```

---

## Reproducing

Requires [`uv`](https://docs.astral.sh/uv/) (Python 3.11+) for the numerical scripts and figures, and [`elan`](https://github.com/leanprover/elan) for the Lean 4 proofs.

```bash
# 1. Core self-test, 23 undeformed JNW algebras under L_*, Spin(d) ray, 2*Sym(9)^def, and M_η(S_10) (~15s)
uv run python -m algebra_phases.verify_jordan

# 2. Reduced (a, b, c) cross-check, large-n α fold curve, Sym(9) ambient scan, and basin radius (~60s)
uv run python -m algebra_phases.alpha_bifurcation --with-basins

# 3. Triang T(n) upper branch (fast low-n range ~3s; pass --ns 12 13 14 15 16 17 --flows for full run)
uv run python -m algebra_phases.probe_triang --ns 7 8 9 10 11

# 4. 8-dim S_n-invariant Matsuo/Ising slice (n = 6..10) + 13 SRG Norton algebras (~40s; pass --quick for ~3s)
uv run python -m algebra_phases.probe_candidates --sn 6 7 8 9 10

# 5. Random-start L-BFGS-B sweeps (m = 8..50 unbiased, plus m = 45 unbiased and trace-biased suite)
uv run python -m algebra_phases.random_basins --ms 8 15 25 36 45 50 --seeds 4 --out random_basins.json
uv run python -m algebra_phases.random_basins --suite-m45 --seeds 4

# 6. Conformal invariance self-test, J_n(F_beta)_0^def ambient spectra (m = 35..65), and 5D cusp curves (~2.5 min)
uv run python -m algebra_phases.traceless_conformal

# 7. Bilinear MLP curvature-probe experiments (pure NumPy, writes into data/)
uv run python bilinear_mlp/experiments.py
uv run python bilinear_mlp/controls.py

# 8. Regenerate all figures from data/*.json
uv run python scripts/make_figures.py

# 9. Verify the Lean 4 proofs and print axioms (downloads Mathlib v4.36.0 cache on first build)
cd lean && lake build && lake env lean Audit.lean
```

## License

MIT (see [LICENSE](LICENSE)).
