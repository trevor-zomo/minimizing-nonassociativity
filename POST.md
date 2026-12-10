# When Non-Associativity Freezes: A Stability Threshold at Dimension 45 for Euclidean Jordan Algebras

*A Lean 4 curvature identity, three short derivations, a mode-crossing ambush at dimension 105, a subtle software bug, and a negative bilinear-MLP probe.*

> **How this started:** This came out of an exploratory, AI-assisted session combining Python experiments with Lean 4 around a basic question in representation: when we encode systems in continuous vector spaces, when does a coupled algebraic rule stop factoring back into independent scalar switches?
>
> Symmetric matrices (two-way interactions) always diagonalize into independent modes; three-way interactions don't. Reducing the question to a single polynomial on symmetric 3-tensors surfaced a sharp lower bound, formalized here in Lean 4, and a dimensional shift starting at dimension 45, where Euclidean Jordan algebras (the matrix algebras underlying quantum observables and Wishart statistics) lock into locally stable basins.
>
> *Scope:* Results below are separated into kernel-checked Lean 4 proofs, short analytic derivations, numerical sweeps, open conjectures, and negative tests (including a bilinear-MLP probe), with Fox (`arXiv:2211.01073`) noted as the closest prior work.

---

Pick a totally symmetric 3-tensor $`T \in \mathrm{Sym}^3(\mathbb{R}^m)`$ of unit Frobenius norm $`\lVert T\rVert_F = 1`$. That single object defines a commutative multiplication on $`\mathbb{R}^m`$ with an invariant inner product:

```math
(x \star y)_c = \sum_{a,b=1}^m T_{abc}\, x_a y_b, \qquad (M_a)_{bc} = T_{abc}.
```

Ask a basic variational question: **what happens when you try to make this algebra associative by minimizing the squared commutator energy**

```math
\mathcal{L}(T) = \sum_{1 \le a < b \le m} \lVert [M_a, M_b]\rVert_F^2 = \mathrm{tr}(G^2) - \sum_{a,b,c,d,e,f} T_{abc} T_{ade} T_{bdf} T_{cef},
```

where $`G_{ab} = \mathrm{tr}(M_a M_b)`$ is the flattening Gram matrix and $`h_a = \mathrm{tr}(M_a)`$ is the trace vector?

The global zeros ($`\mathcal{L}(T) = 0`$) are completely classical: commuting symmetric matrices diagonalize simultaneously, so after an orthogonal rotation $T$ is **ODECO** (orthogonally decomposable). That is just diagonal multiplication $`e_i \star e_j = \lambda_i \delta_{ij} e_i`$ ($`\sum_i \lambda_i^2 = 1`$), i.e., independent scalar switches with zero cross-talk.

Wait until the dimension reaches $m = 45$, though, and something unexpected locks in. A slightly *trace-deformed* copy of the $`9 \times 9`$ real symmetric Jordan algebra $`\mathrm{Sym}(9, \mathbb{R})`$ freezes into a **strict Morse-Bott local minimum** of $`\mathcal{L}(T)`$ at strictly positive curvature, surrounded by an energy barrier in every normal direction. Moreover, bumping only the scalar-curvature weight from $`1`$ to $`\frac{3}{2}`$ of its standard value turns **literal, undeformed** simple Euclidean Jordan algebras ($`X \circ Y = \frac{1}{2}(XY + YX)`$) into exact critical points across all five Jordan-von Neumann-Wigner (JNW) families, with strict local minima past the rank threshold $`n_\star(\beta) = 4 + 4/\beta`$.

This post documents what happened when we tried to break every piece of that observation. Several clean intuitions failed on contact with code or exact algebra; what survived is compact, explicit, and reproducible.

---

## 1. One tensor, three dictionaries (and a Lean 4 foundation)

Because $T$ is totally symmetric, the algebraic curvature tensor $`R_{lijk} = ([M_j, M_k] e_i)_l`$ obeys the algebraic Bianchi and pair symmetries identically. The same object sits at the junction of several established literatures:

- **Tensor optimization:** Boralevi, Draisma, Horobeț, and Robeva (2017) study how the ODECO variety behind orthogonal symmetric tensor decomposition (and related latent-variable/ICA estimators) is cut out by the commutativity equations $`[M_a, M_b] = 0`$. Spurious local minima of $`\mathcal{L}(T)`$ refute global benignness of this basis-free objective.
- **Nonassociative metrized algebras:** Vladimir Tkachev and Daniel J. F. Fox have built a systematic geometric theory of commutative metrized nonassociative algebras via curvature tensors, axial/Jordan algebras, and cubic minimal cones. In particular, Fox's *Sectional nonassociativity of metrized algebras* (`arXiv:2211.01073`, *Ann. Mat. Pura Appl.* 203, 2024) defines sectional nonassociativity from the associator, links nonnegativity to the Norton inequality in Griess/Majorana algebras, and establishes sharp sectional bounds on Hermitian matrices over real Hurwitz algebras; sibling papers study harmonic cubics with isotropic Hessian norm (*Anal. Math. Phys.*, 2021) and Steiner-triple/simplicial algebras (*J. Algebra*, 2022). At a single point, $`[M_a, M_b] = 0`$ is also the WDVV associativity equation.
- **Information geometry:** As in Amari and Nagaoka's framework for dually flat manifolds, for *any* regular exponential family with log-partition function $`\psi(\theta)`$, Fisher metric $`g_{ij} = \partial_i \partial_j \psi`$, and Amari-Chentsov skewness tensor $`C_{ijk} = \partial_i \partial_j \partial_k \psi`$, fourth derivatives cancel in the Levi-Civita curvature ($`\Gamma^p_{ij} = \frac{1}{2} C^p_{ij}`$): $`R^{\mathrm{Fisher}}_{lijk} = -\frac{1}{4}([M_j, M_k]e_i)_l`$. In a $g$-orthonormal frame, the unnormalized identity is $`\mathcal{L}(C) = 8\,\lVert R^{\mathrm{Fisher}}\rVert_F^2`$ (proportional to the Fisher-Rao Kretschmann scalar). Further normalized to $`\lVert C\rVert_g = 1`$:
  - $`S^{\mathrm{Fisher}} = \frac{1}{4}(1 - \lVert h\rVert_g^2)`$ (harmonic tensors $h = 0$ sit at maximal positive Fisher-Rao scalar curvature; $`\lVert h\rVert_g^2 = 1`$ is scalar-flat; $`\lVert h\rVert_g^2 > 1`$ is negative curvature),
  - **ODECO** corresponds to locally Euclidean (independent 1D) exponential families,
  - the **regular $m$-simplex** ($`h = 0`$) is the uniform categorical/multinomial distribution (round sphere $S^m$),
  - **simple Euclidean Jordan algebras** (Faraut and Korányi's symmetric-cone classification) correspond to the Wishart covariance families across $`\mathbb{R}`$, $`\mathbb{C}`$, and $`\mathbb{H}`$ (plus Lorentz cones and rank-3 octonionic $`J_3(\mathbb{O})`$).

*(Sign-convention note: throughout the algebraic derivations, `lean/HarmonicCubic/Defs.lean`, and `bilinear_mlp/metrics.py`, we write $`R = M_h - G = -4\,\mathrm{Ric}^{\mathrm{Fisher}}`$ and $`s = \lVert h\rVert^2 - \lVert T\rVert_F^2 = -4\,S^{\mathrm{Fisher}}`$, so $`\lVert h\rVert^2 > \lVert T\rVert_F^2`$ has positive algebraic $`s`$ and negative Fisher-Rao scalar curvature.)*

Applying the classical Singer-Thorpe (1969) orthogonal decomposition of algebraic curvature tensors splits $`\mathcal{L}(T)`$ into Weyl, traceless-Ricci, and scalar pieces for every $`m \ge 3`$:

```math
\mathcal{L}(T) = \tfrac{1}{2}\lVert W\rVert_F^2 + \frac{2}{m-2}\lVert \mathrm{Ric}_0\rVert_F^2 + \frac{1}{m(m-1)}\bigl(\lVert h\rVert^2 - \lVert T\rVert_F^2\bigr)^2.
```

We formalized this splitting and five consequences in Lean 4 (`v4.36.0` + Mathlib) under [`lean/Statement.lean`](lean/Statement.lean), verified locally by `lake env lean Audit.lean` with zero `sorry` and strictly the standard axioms `[propext, Classical.choice, Quot.sound]`:

1. `main_weyl_ricci_scalar`: the exact three-term decomposition above for every $`m \ge 3`$.
2. `main_dim_two_identity_and_bounds`: for $m = 2$, $`\mathcal{L}(T) = \frac{1}{2}(\lVert T\rVert_F^2 - \lVert h\rVert^2)^2`$, bounded above by $`\frac{1}{2}\lVert T\rVert_F^4`$ overall and by $`\frac{1}{18}\lVert T\rVert_F^4`$ on the sector $`\lVert h\rVert^2 \ge \lVert T\rVert_F^2`$ (attained at $`\lVert h\rVert^2 / \lVert T\rVert_F^2 = 4/3`$; the univariate Gaussian $`\mathcal{N}(\mu, \sigma^2)`$ sits in the interior of this sector at $`\lVert h\rVert_g^2 / \lVert C\rVert_g^2 = 9/7`$, giving $`\mathcal{L} / \lVert C\rVert_g^4 = 2/49`$; the Lean theorem proves the upper bounds, not attainment of $`1/18`$).
3. `main_harmonic_bounds`: whenever $T$ is harmonic ($`h = 0`$, $`m \ge 2`$), $`\mathcal{L}(T) \ge \frac{1}{m-1}\lVert G\rVert_F^2 \ge \frac{1}{m(m-1)}\lVert T\rVert_F^4`$.
4. `main_simplex_attainment`: the centered regular $m$-simplex cubic attains exact equality.
5. `main_harmonic_rigidity`: **only** positive scalar multiples of centered regular $m$-simplex cubics attain the harmonic floor (the companion audited lemma `HarmonicCubic.liftTensor_comm_zero` records the flat ODECO lift to $`\mathbb{R}^{m+1}`$).
6. `main_lorentzian_twin`: for every $`m \ge 2`$, $`2x_0^3 + 3x_0 \sum_{i \ge 1} x_i^2`$ has constant curvature with $`\lVert h\rVert^2 > \lVert T\rVert_F^2`$ and hits the scalar-gap bound with $`W = \mathrm{Ric}_0 = 0`$.

*(Caveat: our check of Fox `arXiv:2211.01073` relied on published search summaries rather than a full PDF line-by-line reading, so we treat `lean/` as a verified base rather than a formal novelty claim on individual curvature identities.)*

---

## 2. Exact undeformed Jordan algebras freeze above $`n_\star(\beta) = 4 + 4/\beta`$

Under standard $`\mathcal{L}(T)`$, `Sym(n, ℝ)` must undergo a small trace deformation (`h² = 2.1511` instead of `1.7857` at `n = 9`) to become critical. Embed $`\mathcal{L}`$ in the two-parameter quadratic curvature family ($`m \ge 3`$):

```math
\mathcal{L}_{\alpha,\gamma}(T) = \tfrac{1}{2}\lVert W\rVert_F^2 + \alpha\,\lVert \mathrm{Ric}_0\rVert_F^2 + \gamma\,\bigl(\lVert h\rVert^2 - \lVert T\rVert_F^2\bigr)^2.
```

Solving for the weights $`(\alpha_\star, \gamma_\star)`$ that annihilate the Riemannian gradient on **literal, undeformed** simple Euclidean Jordan algebras selects $`\alpha_\star = \alpha_{\mathrm{std}} = \frac{2}{m-2}`$ and $`\gamma_\star = \frac{3}{2}\gamma_{\mathrm{std}} = \frac{3}{2m(m-1)}`$, independent of both rank $`n \ge 2`$ and Peirce dimension $`\beta`$:

```math
\mathcal{L}_\star(T) = \sum_{a<b}\lVert [M_a, M_b]\rVert_F^2 + \frac{1}{2m(m-1)}\bigl(\lVert h\rVert^2 - \lVert T\rVert_F^2\bigr)^2.
```

On a unit-skewness exponential family ($`\lVert C\rVert_g = 1`$), this reads $`\frac{1}{8}\mathcal{L}_\star(C) = \lVert R^{\mathrm{Fisher}}\rVert_F^2 + \frac{1}{m(m-1)}(S^{\mathrm{Fisher}})^2`$.

The proof takes three short steps ([Appendix A](#appendix-a-universal-undeformed-criticality)). Because every $`[M_a, M_b]`$ is an inner derivation of a Jordan algebra, $`\nabla \mathcal{L}(T) = 2\,\mathrm{sym}_3(R \cdot T)`$. On every simple Euclidean Jordan algebra of dimension $`m = n + \frac{\beta}{2}n(n-1)`$, the operator $`R = \frac{\beta n}{4}(I - u \otimes u)`$ vanishes on the normalized unit $`u = e/\sqrt{n}`$ and is scalar on $`e^\perp`$, so its single non-radial gradient term cancels identically against $`\nabla[(\lVert h\rVert^2 - \lVert T\rVert_F^2)^2]`$ at $`c_s = \frac{1}{2m(m-1)}`$. For rank $`n \ge 3`$ ($`\beta \in \{1, 2, 4, 8\}`$), $`(\alpha_\star, \gamma_\star)`$ is unique. For rank $n = 2$, the spin factors $`\mathrm{Spin}(d) = \mathbb{R} e \oplus \mathbb{R}^d`$ ($`m = d + 1 \ge 3`$) exist for *every* positive integer Peirce dimension $`\beta = d - 1 \ge 1`$, have vanishing trace-free product $`T_\ast = 0`$, and are critical along the entire 1-parameter ray $`\gamma / \gamma_{\mathrm{std}} = \frac{3}{2}\,\alpha / \alpha_{\mathrm{std}}`$.

A second short calculation ([Appendix B](#appendix-b-highest-weight-eigenvalue-for-rank-ge-3)) applies the Riemannian Hessian on any trace-deformed rank-$`n \ge 3`$ critical point $T(a, b, c)$ ($`c \neq 0`$) to the highest-weight trace-free tensor $`V = \frac{1}{\sqrt{2}}(z^{\otimes 3} + \bar z^{\otimes 3})`$, where $`z = \frac{1}{2}(p_1 - p_2 + i\sqrt{2}\,f)`$ satisfies $`z \circ z = 0`$. (We denote its eigenvalue $`\lambda_{[6]}`$ after the $`\mathrm{SO}(n)`$ Young partition for $`\mathrm{Sym}(n, \mathbb{R})`$; for other families it lives in the analogous multiplicity-1 Cartan component of $`\mathrm{Sym}^3(J_0)`$.) By the Peirce relations, $`(M_z^\star)^2 = \lVert z \star \bar z\rVert^2 (z \otimes z)`$, so $V$ is an exact normal eigenvector, all first variations $dh, dG, dB, dR, ds$ vanish, and eliminating the sphere Lagrange multiplier via $c$-stationarity cancels all four parameters $`(a, b, \alpha, \gamma)`$:

```math
\lambda_{[6]}(T) = \frac{\beta c^2}{2}\!\left(n - 4 - \frac{4}{\beta}\right) \qquad (n \ge 3,\ \text{unnormalized } T;\ \text{divide by } \lVert T\rVert_F^2 \text{ on the unit sphere}).
```

Thus, across the entire $`(\alpha, \gamma)`$ plane and every trace deformation $(a, b)$ (including fixed-$`\lVert h\rVert^2`$ and fixed-$`\mathrm{Ric}_0`$ slices), every rank-$`n \ge 3`$ deformed simple Euclidean Jordan algebra is unstable for $`n < n_\star(\beta) = 4 + 4/\beta`$ and has a zero normal eigenvalue (precluding strict Morse-Bott local minimality) at $`n = n_\star(\beta)`$. For $n = 2$, $`T_\ast = 0`$ removes the $c$-equation, and along the spin-factor critical ray $`\alpha = k\,\alpha_{\mathrm{std}}`$, $`\gamma = \frac{3}{2}k\,\gamma_{\mathrm{std}}`$, the lowest normal eigenvalue scales linearly as $`\lambda_{\min}\lVert T_J\rVert_F^2 = -k(\beta + 2)`$.

Plugging $`n_\star(\beta)`$ into $`m = n + \frac{\beta}{2}n(n-1)`$ gives the critical dimension

```math
m_\star(\beta) = 6\beta + 18 + \frac{12}{\beta},
```

which hits $m = 36$ simultaneously for real `Sym(8, ℝ)` and complex `Herm(6, ℂ)`, hits $m = 45$ for quaternionic `Herm(5, ℍ)`, and leaves the exceptional Albert algebra $`J_3(\mathbb{O})`$ ($`n = 3 < 4.5`$, $m = 27$) unstable. At $n = 4$, all three classical lines cross at $`\lambda_{[6]} = -2`$, independent of $`\beta`$.

![JNW stability threshold across all five families under L_* and Matsuo M_eta(S_10) barrier](figures/01_jnw_stability.png)

Using a matrix-free Hessian that exploits the $`K_4`$ symmetry identity $`\mathrm{sym}_3(D^2(-I_2)(T)[V]) = -12\,\mathrm{sym}_3(P^\top V_{(2)})`$ and projects out the $`\mathfrak{so}(m)`$ orbit via its $`n_{\mathrm{rot}} \times n_{\mathrm{rot}}`$ Gram matrix ([`algebra_phases/core.py`](algebra_phases/core.py)), we checked the full ambient normal spectrum on **23 undeformed JNW algebras** across all five families plus 15 checks along the `Spin(2..6)` critical ray ([`algebra_phases/verify_jordan.py`](algebra_phases/verify_jordan.py), [`data/jordan_exact_results.json`](data/jordan_exact_results.json)). Every undeformed case satisfied $`\lVert g_R\rVert \in [1.6 \times 10^{-17}, 2.4 \times 10^{-16}]`$ and matched the formula above to $`< 10^{-12}`$:

| Family | $`\beta`$ | `n` tested | `m` | Zero-mode crossing (`λ_min = 0`) | Verified strict local minima (`λ_min · ‖T_J‖²`) |
|---|---:|---|---|---|---|
| `Spin(2, 3, 4, 5, 9)` | `1, 2, 3, 4, 8` | `2` | `3, 4, 5, 6, 10` | none | none (`-3.0, -4.0, -5.0, -6.0, -10.0`) |
| `Sym(n, ℝ)` | `1` | `3..10` | `6..55` | `Sym(8, ℝ)` (`m = 36`, `aut = 28`) | `Sym(9)` (`+0.5`, `m = 45`), `Sym(10)` (`+1.0`, `m = 55`) |
| `Herm(n, ℂ)` | `2` | `3..7` | `9..49` | `Herm(6, ℂ)` (`m = 36`, `aut = 35`) | `Herm(7)` (`+1.0`, `m = 49`) |
| `Herm(n, ℍ)` | `4` | `3..6` | `15..66` | `Herm(5, ℍ)` (`m = 45`, `aut = 55`) | `Herm(6)` (`+2.0`, `m = 66`) |
| `J₃(𝕆)` | `8` | `3` | `27` | none | none (`-6.0`, `aut = 52 = dim F₄`) |

*Important direct-sum distinction (and proof gap):* Because standard $`\mathcal{L}`$ is additive on orthogonal direct sums ($`\mathcal{L}(A \oplus B) = \mathcal{L}(A) + \mathcal{L}(B)`$), balanced direct sums of **super-threshold** deformed simple EJAs also stay strictly stable. In [`algebra_phases/verify_jordan.py`](algebra_phases/verify_jordan.py), an exact orthogonal block decomposition of $`(\mathrm{Sym}(9, \mathbb{R})^{\mathrm{def}} \oplus \mathrm{Sym}(9, \mathbb{R})^{\mathrm{def}})/\sqrt{2}`$ ($`m = 90`$, $`D = 125{,}580`$, cross-checked against full 12D `FastSphereHessian` on $`2 \cdot \mathrm{Sym}(3, \mathbb{R})^{\mathrm{def}}`$ to $`< 10^{-12}`$) confirms strict positivity in every normal sector: within-block min `0.00193`, relative-weight mode `0.03401`, cross $`Q_1^\perp \otimes B_2`$ min `0.01816`, and cross $`(Q_1 \otimes B_2) \oplus (B_1 \otimes Q_2)`$ nonzero eigenvalues $`\ge \frac{4}{3} g_{\min} \approx 0.02885`$. (Adding an ODECO summand `ℝ` or zero-padding into $m + 1$ dimensions is *not* stable, since $`\mathcal{L}(\cos t\, T_0 \oplus \sin t\, e^{\otimes 3}) = \cos^4 t\, \mathcal{L}(T_0)`$ gives eigenvalue $`-4\mathcal{L}(T_0) < 0`$ at $t = 0$. Likewise, under $`\mathcal{L}_\star`$, the $`c_s s^2`$ term creates uncancelled cross-block trace terms, so direct sums of undeformed simple EJAs are not critical.) Finally, all-$`n`$ positivity of the higher `Aut(J)` isotypic blocks for $`n > n_\star(\beta)`$ is verified numerically through `Sym(10, ℝ)`, `Herm(7, ℂ)`, and `Herm(6, ℍ)`, not yet proved symbolically for arbitrary $n$.

---

## 3. Searching for non-Jordan minima (and the ambush at `n = 15`)

To test whether Euclidean Jordan algebras are special or just the first entry in a zoo of stable axial, Griess, and combinatorial algebras, we probed three natural families under standard $`\mathcal{L}`$:

- **Matsuo / Ising algebras $`M_\eta(S_n)`$** (Hall, Rehren, and Shpectorov 2015, where $`M_{1/2}(S_n) \cong \mathrm{Sym}(n - 1, \mathbb{R})`$; Panel B above and [`algebra_phases/probe_candidates.py`](algebra_phases/probe_candidates.py)): Along $`M_\eta(S_{10})`$ ($`m = 45`$, [`data/matsuo_s10.json`](data/matsuo_s10.json)), energy rises from `0` (ODECO, $`\eta = 0`$) past the Ising value ($`\eta = 1/4`$) over a barrier (`η ≈ 0.37` on $`\mathcal{L}`$, `η ≈ 0.35` on $`\mathcal{L}_\star`$) into exact `Sym(9, ℝ)` ($`\eta = 1/2`$, critical for $`\mathcal{L}_\star`$). Running multi-start `BFGS` over the full 8-dimensional $`S_n`$-invariant subspace of $`\mathrm{Sym}^3(\mathbb{R}^{\binom{n}{2}})`$ for $`n = 6..10`$ ([`data/candidates_results.json`](data/candidates_results.json); note `BFGS` locates *slice-local minima*, not general saddles) found extra discrete `aut = 0` saddles only at `n = 6` (`-0.1209`) and `n = 7` (`-0.0820`). For `n = 8, 9, 10`, every nonzero slice-local minimum recovered enhanced symmetry from discrete $`S_n`$ to continuous $O(n - 1)$ deformed `Sym(n - 1, ℝ)` (`aut = 21, 28, 36`; `λ_min = -7.42e-3, -1.39e-9, +3.86e-3`).
- **Unitalized Norton (Griess-type) algebras $`\mathbb{R}\cdot 1 \oplus V`$:** All 13 strongly regular graph eigenspaces saved in [`data/candidates_results.json`](data/candidates_results.json) are either vanishing (`Schläfli V₆`) or strongly unstable saddles: `Hamming H(2, 4..8)` (`m = 10..50`, `λ_min / L = -7.875, -7.247, -7.377, -7.698, -8.086`), `Petersen V₅` (`-11.684`), `Clebsch V₁₀` (`-11.205`), `Paley P(13, 17, 29)` (`-8.161, -7.211, -5.322`), and `Hoffman-Singleton V₂₁, V₂₈` (`-3.840, -7.462`).
- **The close call (`Triang T(n) = ℝ·1 ⊕ [n−2, 2]`):** Hollow zero-row-sum symmetric $`n \times n`$ matrices (discrete symmetry `aut = 0`, dimension $`m = \frac{(n-1)(n-2)}{2} = \dim \mathrm{Sym}(n-2)`$, bounded RMS Jordan defect `J_rms` rising from `0.162` at `n = 7` and `0.193` at `n = 8` to `0.21–0.24` across `n = 9..16`; not logged at `n = 17`). Blending compressed matrix multiplication $`\mathrm{tr}(X^3)`$ with a shrinking negative entrywise cube $`\sum X_{ij}^3`$ (`sch/mat` moving from `-0.2313` at `n = 7` to `-0.0155` at `n = 17`) produced an ambient critical branch whose smallest eigenvalue climbed steadily toward zero: `-9.08 L` (`n = 7`), `-6.06 L` (`8`), `-4.36 L` (`9`), `-3.27 L` (`10`), `-2.48 L` (`11`), `-1.85 L` (`12`), `-1.15 L` (`13`), `-0.60 L` (`14`). A linear fit from `n = 11..14` pointed straight across zero by `n = 15` (`m = 91`).

Extending the matrix-free Hessian out to $n = 17$ ($`m = 120`$, ambient dimension $`D = 295{,}240`$, [`algebra_phases/probe_triang.py`](algebra_phases/probe_triang.py), [`data/triang_flow_results.json`](data/triang_flow_results.json)) exposed a mode crossing instead:

![Triang T(n) ambient eigenvalue trajectory from n=7 to n=17 and zoomed mode crossing at n=14..17](figures/02_triang_mode_crossing.png)

The dominant trace-free (`dh_V = 0`) mode really did cross above zero between `n = 15` (`-0.1678 L`) and `n = 16`. Before it crossed, however, two quieter negative clusters entered our `k = 8` Lanczos window and stayed below zero (verified to max Rayleigh residual `≤ 1.65e-13` at `n = 14, 15, 16`, with `1.64e-13` at `n = 15`, and `eigsh` tolerance `5e-6` at `n = 17`):

1. A trace-coupled cluster (`dh_V ≈ 0.003–0.009`) flattening at `-0.2422 L` (`n = 14`), `-0.2283 L` (`15`), `-0.2188 L` (`16`), and `-0.2114 L` (`17`).
2. A tiny secondary cluster at `-0.0203 L` (`n = 14`, from `data/triang_hi_results.json`), `-0.0164 L` (`15`), `-0.0139 L` (`16`), and `-0.0122 L` (`17`).

Perturbing `±0.02` along two orthogonal vectors (`mode_idx = 0, 1`) inside the *degenerate leading eigenspace* for each `n = 11..15` and running L-BFGS-B sent **20 / 20** runs (including `4 / 4` off `T(15)`'s newly leading `-0.2283 L` cluster) straight to ODECO (`L < 1e-4`, `h² ≈ 1.000`, `J_rms = 0.000`). *(The secondary `-0.1678 L` and `-0.0164 L` clusters at `n = 15` were not separately perturbed.)*

---

## 4. A backwards guess, a bug catch, and the `α` phase boundary

Can you adjust $`(\alpha, \gamma)`$ to remove the `Sym(9, ℝ)` trap while keeping $`\mathcal{L}_{\alpha,\gamma} > 0`$ away from ODECO?

- **Wrong guess:** Because deformed `Sym(9, ℝ)` sits at $`\lVert h\rVert^2 = 2.1511`$ while paying only a small fraction of its energy in the scalar term, we guessed that cranking up $`\gamma`$ to pin $`\lVert h\rVert^2 \approx 1`$ would erase the trap. It slightly strengthened it instead (`λ_min: +3.864e-3` at $`\gamma_{\mathrm{std}}`$ vs. `+4.185e-3` at $`\gamma = 1.0`$). Appendix B explains why: $`\lambda_{[6]}`$ does not see $`\gamma`$ directly.
- **Software bug masquerading as a phase boundary:** Sweeping the traceless-Ricci weight $`\alpha`$ downward initially made `Sym(8, 9)` vanish between `0.50×` and `0.80× α_std`. Cross-checking against the exact closed-form reduced `(a, b, c)` polynomial caught a bug in an early version of `coeff_rs`: passing `gamma=None` zeroed the offset `c_s = 0` instead of holding $`\gamma = \gamma_{\mathrm{std}}`$ fixed, shifting the effective scalar weight to $`\gamma_{\mathrm{eff}} = \gamma_{\mathrm{std}} + (\alpha - \alpha_{\mathrm{std}})/m`$, which hits zero at $`\alpha / \alpha_{\mathrm{std}} = m / (2(m - 1)) = 45/88 \approx 0.511364`$ on `Sym(9)`. Fixed and regression-tested in [`algebra_phases/core.py`](algebra_phases/core.py).

Holding $`\gamma = g_m / (m(m-1))`$ genuinely fixed ([`algebra_phases/alpha_bifurcation.py`](algebra_phases/alpha_bifurcation.py), [`data/alpha_bifurcation_results.json`](data/alpha_bifurcation_results.json)) yields the actual phase boundary:

![Universal large-n alpha fold curve, Sym(9) ambient eigenvalue drop preceding the fold, and capture radius](figures/03_alpha_phase_diagram.png)

**1. Universal large-$`n`$ fold (Panel A).** Expanding the exact reduced `(a, b, 1)` energy at $`a = x\sqrt{\kappa/d}`$, $`b = z\sqrt{\kappa}`$, $`u = x^2`$ ([Appendix C](#appendix-c-asymptotic-derivation-of-the-large-n-fold)) proves that as $`n \to \infty`$, independently of Dyson index $`\beta`$, the trace-deformed critical branch undergoes a pitchfork (unfolded into a saddle-node fold at finite $n$) along

```math
\frac{\alpha_c}{\alpha_{\mathrm{std}}} \to \frac{g_m}{2g_m + 3}, \qquad h_c^2 \to 1 + \frac{3}{2g_m}
```

(`1/5` at $`\gamma_{\mathrm{std}}`$, `1/4` at $`\gamma_\star`$, approaching `1/2` as $`g_m \to \infty`$). Numerical continuation at $n = 2000$ matches this curve across $`\mathbb{R}, \mathbb{C}, \mathbb{H}`$ (max absolute error in $`\alpha_c / \alpha_{\mathrm{std}}`$ is `5.93e-4` at `g_m = 0.5, ℍ`, and in $`h_c^2`$ is `0.035` at `g_m = 0.2, ℍ`, reflecting float64 cancellation where $`m \approx 8 \times 10^6`$).

**2. Ambient instability precedes the fold (Panel B).** On `Sym(9, ℝ)` ($`m = 45`$, `dim_aut = 36`, $`\lVert g_R\rVert < 10^{-16}`$ along the branch), $`\lambda_{[6]}`$ stays positive right up to the `0.176520×` fold, yet a *different* normal mode turns negative just beforehand (`+3.818e-3` at `0.25×` vs. `-1.239e-2` at `0.18×`). At fixed $`\gamma = 1.0`$ ($`h^2 \approx 1`$), the fold disappears (the branch shrinks smoothly with $`c \to 0`$ as $`\alpha \to 0`$, and the dotted amber $`\lambda_{[6]}`$ curve bends downward while staying positive), yet an ambient mode still makes `Sym(9, ℝ)` a saddle between `0.50×` (`+4.128e-3`) and `0.25×` (`-2.392e-2`).

**3. Real basin, vanishing fractional volume (Panel C).** Perturbing exact `Sym(9, ℝ)` ($`D = 16{,}215`$) by a random orthogonal angle $`\theta`$ traps `4/4` L-BFGS-B runs out to $`\theta = 0.20\text{ rad}`$ (`~11.5°`, all converging with $`\max\lVert g_R\rVert \le 2.31 \times 10^{-7}`$) and `0/4` at $`\theta = 0.30, 0.45\text{ rad}`$ under both $`\mathcal{L}_{\mathrm{std}}`$ and $`\mathcal{L}_\star`$. Dropping $`\alpha`$ to `0.15× α_std` (still strictly positive-definite on $`(W, \mathrm{Ric}_0, S)`$) traps `0/4` runs even at $`\theta = 0.05\text{ rad}`$ (`~2.9°`). From generic starts, the basin has negligible spherical volume: across all **50 / 50** saved starts in this repo (`26/26` unbiased across `m = 8, 15, 25, 36, 45, 50` in [`data/random_basins.json`](data/random_basins.json), plus `24/24` unbiased and trace-biased `trace_mix = 0.35` starts at `m = 45` across $`\mathcal{L}_{\mathrm{std}}`$, $`\mathcal{L}_\star`$, and `0.15× α_std` in [`data/random_basins_m45.json`](data/random_basins_m45.json), `max_L ≤ 7.08e-10`), L-BFGS-B flowed straight to ODECO.

---

## 5. Two open conjectures (and clear limits)

What holds up here belongs to nonassociative algebra, ODECO optimization, and information geometry. It is not a derivation of quantum mechanics (indeed, complex rank `2..6` systems including qubits and qutrits are all unstable here), and it does not speed up practical ODECO solvers (since blind L-BFGS already misses `Sym(9)` cleanly). Two crisp open questions remain:

1. **Conjecture 1 (Local minima of $`\mathcal{L}`$ and $`\mathcal{L}_\star`$):** On $`S(\mathrm{Sym}^3(\mathbb{R}^m))`$, are the only strict Morse-Bott local minima (a) under $`\mathcal{L}_\star(T)`$, ODECO tensors and undeformed simple Euclidean Jordan algebras with $`n > 4 + 4/\beta`$, and (b) under standard $`\mathcal{L}(T)`$, ODECO tensors and *balanced orthogonal direct sums* ($`w_r^2 \propto \mathcal{L}(\hat{T}_r)^{-1}`$) of trace-deformed simple Euclidean Jordan algebras, each with $`n_r > 4 + 4/\beta`$? *(Finite sweeps cannot rule out tiny-volume exotic islands, and `Triang T(n)` remaining negative past `n = 17` is empirical.)*
2. **Conjecture 2 (Low-$`\alpha`$ ODECO benignness):** For $`0 < \alpha < \frac{1}{5}\alpha_{\mathrm{std}}`$ and $`\gamma = \gamma_{\mathrm{std}}`$ (safely below the fold and ambient instability of every Jordan family), is $`\mathcal{L}_{\alpha,\gamma}`$ globally free of spurious local minima on $`S(\mathrm{Sym}^3(\mathbb{R}^m))`$ in every dimension $m$?

*(Also open on the proof side: finishing the symbolic all-$`n`$ positivity check on the remaining `Aut(J)` isotypic Hessian blocks of $`\mathcal{L}_\star`$ for $`n > 4 + 4/\beta`$.)*

---

## 6. Negative test: do trained bilinear MLPs find Jordan algebras?

Because a gated bilinear MLP $`f(x) = D((Wx) \odot (Vx))`$ implements a 3-tensor $A$, we initially tested whether small pure-NumPy bilinear MLPs trained with hand-rolled `AdamW` ([`bilinear_mlp/`](bilinear_mlp/), [`data/bilinear_results.json`](data/bilinear_results.json), [`data/bilinear_controls_results.json`](data/bilinear_controls_results.json)) naturally settle onto regular simplices under sparse superposition or onto Jordan algebras on finite-group multiplication.

*Metric note:* The scripts in `bilinear_mlp/metrics.py` measure a **different, unbounded** squared Jordan ratio than `algebra_phases/core.py`. In `core.py` (used in Sections 2 and 3), we report the pooled-RMS ratio

```math
J_{\mathrm{rms}}(T) = \sqrt{\frac{\mathbb{E}\,\lVert [M_x, M_{x \star x}]\rVert_F^2}{\mathbb{E}\,\lVert M_x M_{x \star x}\rVert_F^2}} \in [0, 2]
```

(evaluated on 8 fixed-seed unit Gaussian vectors; bounded by `2` because $`M_x`$ and $`M_{x\star x}`$ are real symmetric). In `bilinear_mlp/metrics.py`, `jordan_defect` instead computes the unsquare-rooted commutator-normalized ratio

```math
J_{\mathrm{sq}}(T) = \frac{\mathbb{E}\,\lVert [M_x, M_{x \star x}]\rVert_F^2}{\mathbb{E}\,\lVert [M_x, M_y]\rVert_F^2 \cdot \mathbb{E}\,\lVert x \star x\rVert^2},
```

which can exceed `2` and amplifies floating-point residuals when $`\mathcal{L}(T) \to 0`$ (accounting for `0.538` and `0.664` on unconstrained `Indep square` fits in `data/bilinear_results.json`, vs. `0.000` on `sym-T` and on rotated `Sym(3)` and `Sym(4)` controls, all recovered cleanly on random orthogonal rotations $`Q \in O(m)`$).

![Bilinear MLP negative test: superposition readout shift at m=6 and untied group grokking trajectories](figures/04_bilinear_mlp_falsification.png)

Both applied hypotheses failed:

- **Group multiplication stays non-Jordan, even after grokking.** Untied cross-slot runs on $`\mathbb{Z}_{17}`$ ($`m = 18`$) and $`S_4`$ ($`m = 24`$) both reached `1.000` test accuracy while $`J_{\mathrm{sq}}`$ moved *up* (`1.38 → 7.32 → 3.07` for $`\mathbb{Z}_{17}`$; `1.31 → 2.65` for $`S_4`$). Total symmetrization drops roughly two-thirds of the learned tensor energy there (`sym_frac = 0.345` and `0.363`), so `controls.py` also records the unsymmetrized `raw_J` (`1.47` and `1.22` at epoch 5,000), confirming the raw tensors are not Jordan either. Unordered-pair `sym tied` runs (`Z₁₁, Z₁₇, S₄`) did not finish grokking by epoch 5,000 (`te = 0.056–0.389`, `h² = 0.245–0.528`, `L · r_G` dropping `2.36×–8.39×`, `J_sq = 3.78–5.39`), and whitening embedding covariance on `S₄ sym tied` still gave `w_J = 4.13` (`m = 18`) and `6.85` (`m = 24`). Full-table `ord tied+pos` fits (`S₃, Z₁₀, D₄, A₄` in `data/bilinear_results.json`) sat near scalar-flatness (`h² = 1.017–1.261`) yet stayed non-Jordan (`J_sq = 0.901–1.293`).
- **Sparse superposition did not collapse to the regular simplex.** At `m = 6` (3-seed means, `N ∈ {6, 7, 8, 12}`), `linear_nobias_sq` and `1hot_sq` hit the Eckart-Young rank ceiling (`mse ≈ 0.14–0.51` for `N > 6`). By contrast, `relu_sq` reached `mse = 0.012` at `N = 7` with symmetry dropping from `0.975` to `0.559` and symmetrized curvature jumping from `0.104` to `1.679` (far above the regular 6-simplex floor `0.254`). *Caveat:* this only checks a single width (`m = 6`), four values of `N`, and `relu_sq` includes a learned readout bias while the two linear baselines in `controls.py` omit bias, so we treat it purely as a negative test of the regular-simplex guess rather than a general claim about neural superposition.

---

## Appendix A: Universal undeformed criticality

Let $`(J, \circ, \langle\cdot,\cdot\rangle)`$ be a simple Euclidean Jordan algebra of rank $`n \ge 2`$, Peirce dimension $`\beta`$, and dimension $`m = n + \frac{\beta}{2}n(n-1) \ge 3`$, equipped with the canonical trace inner product $`\langle X, Y \rangle = \mathrm{tr}_J(X \circ Y)`$ in which primitive idempotents have unit norm and the identity $e$ satisfies $`\lVert e\rVert^2 = n`$. Write $`\mathrm{sym}_3(X)_{abc} = \frac{1}{6}\sum_{\sigma \in S_3} X_{\sigma(a)\sigma(b)\sigma(c)}`$ (orthogonal projection onto $`\mathrm{Sym}^3(J)`$) and $`(A \cdot T)_{bij} = \sum_k A_{bk} T_{kij}`$. Set $`u = e/\sqrt{n}`$ and split $`J = \mathbb{R} u \oplus J_0`$.

**1. Gram, trace, and Ricci operators.** Since $`M_e = I`$, we have $`M_u = \frac{1}{\sqrt{n}}I`$. Every simple Euclidean Jordan algebra has trace-form proportionality $`\mathrm{tr}(M_x) = \frac{m}{n}\mathrm{tr}_J(x)`$ (so $`\mathrm{tr}(M_x) = 0`$ on $`J_0`$), giving trace vector $`h = \frac{m}{\sqrt{n}}u`$ and $`B = M_h = \frac{m}{n}I`$. For a primitive idempotent $`p_1 = \frac{1}{n}e + x_1`$ ($`x_1 \in J_0`$, $`\lVert x_1\rVert^2 = \frac{n-1}{n}`$), $`M_{p_1}`$ has eigenvalues `1` (mult. `1`) and `1/2` (mult. $`\beta(n-1)`$), so $`\mathrm{tr}(M_{p_1}^2) = 1 + \frac{\beta}{4}(n-1)`$. Since $`\mathrm{tr}(M_e^2) = m = n\bigl(1 + \frac{\beta}{2}(n-1)\bigr)`$ and $`\mathrm{Aut}(J)`$ acts irreducibly on $`J_0`$ (including $`O(d)`$ acting on $`\mathbb{R}^d`$ at $n = 2$), Schur's lemma gives $`G = \frac{m}{n} u\otimes u + \lambda_G(I - u\otimes u)`$ with $`\lambda_G = 1 + \frac{\beta(n-2)}{4}`$. Hence $`R := B - G`$ is

```math
R = \rho\,(I - u\otimes u), \qquad \rho = \frac{m}{n} - \lambda_G = \frac{\beta n}{4},
```

and the algebraic scalar invariant is $`s := \lVert h\rVert^2 - \lVert T\rVert_F^2 = \mathrm{tr}(R) = (m - 1)\rho`$.

**2. Gradient of $`\mathcal{L}(T) = \frac{1}{2}\sum_{a,b}\lVert [M_a, M_b]\rVert_F^2`$.** Differentiating along $`V \in \mathrm{Sym}^3(J)`$ and using skew-symmetry of $`[M_a, M_b]`$ gives

```math
\langle \nabla\mathcal{L}(T), V \rangle = 2\sum_{a,b} \langle [M_a, M_b], [M_a, V_b] \rangle = -2\sum_{a,b} \langle [[M_a, M_b], M_a], V_b \rangle.
```

Because $J$ is a Jordan algebra, every $`D_{a,b} = [M_a, M_b]`$ is a derivation of $J$, so $`[[M_a, M_b], M_a] = M_{[M_a, M_b]a}`$. For any $`b, c \in J`$,

```math
\sum_a \langle c, [M_a, M_b]a \rangle = \sum_a \bigl(\langle M_a c, M_a b\rangle - \langle b\circ c, a^2\rangle\bigr) = G(b, c) - B(b, c) = -R(b, c),
```

so $`-\sum_a [[M_a, M_b], M_a] = M_{Rb}`$, giving $`\nabla\mathcal{L}(T) = 2\,\mathrm{sym}_3(R \cdot T)`$. *(Taking $`V = T`$ yields $`\mathcal{L}(T) = \frac{1}{2}\mathrm{tr}(RG) = \frac{1}{2}(m-1)\rho\lambda_G`$.)*

**3. Cancellation at $`c_s = \frac{1}{2m(m-1)}`$ and uniqueness.** Substituting $`R = \rho(I - u\otimes u)`$, $`M_u = \frac{1}{\sqrt{n}}I`$, and $`\frac{1}{\sqrt{n}}u = \frac{1}{m}h`$,

```math
\nabla\mathcal{L}(T) = 2\rho\,T - \frac{2\rho}{m}\,\mathrm{sym}_3(h \otimes I).
```

Meanwhile, $`\nabla\bigl[c_s(\lVert h\rVert^2 - \lVert T\rVert_F^2)^2\bigr] = 4 c_s s\,\bigl(\mathrm{sym}_3(h \otimes I) - T\bigr) = 4 c_s (m-1)\rho\,\bigl(\mathrm{sym}_3(h \otimes I) - T\bigr)`$. Adding them cancels $`\mathrm{sym}_3(h \otimes I)`$ identically when

```math
4 c_s (m - 1) = \frac{2}{m} \iff c_s = \frac{1}{2m(m-1)},
```

i.e., $`\gamma_\star = \gamma_{\mathrm{std}} + c_s = \frac{3}{2m(m-1)}`$ at $`\alpha_\star = \alpha_{\mathrm{std}} = \frac{2}{m-2}`$. The remaining gradient is purely radial, $`\nabla\mathcal{L}_\star(T) = \frac{2(m-1)\rho}{m} T`$, so by Euler's identity $`\mathcal{L}_\star(\hat{T}_J) = \frac{(m-1)\rho}{2m\lVert T_J\rVert_F^2} = \frac{\beta n(m-1)}{8m\lVert T_J\rVert_F^2}`$.

To check uniqueness, differentiate $`\lVert R\rVert_F^2 = \lVert M_h - G\rVert_F^2`$: $`\nabla\lVert R\rVert_F^2 = \mathrm{sym}_3(2 R \otimes h + 2 w \otimes I - 4 R \cdot T)`$, where $`w_c = \sum_{a,b} R_{ab} T_{abc} = \frac{\rho(m-1)}{m} h_c`$. Plugging in $`R = \rho(I - u\otimes u)`$ and $`h = \frac{m}{\sqrt{n}}u`$ gives

```math
\nabla\bigl(c_r \lVert R\rVert_F^2\bigr) = c_r \rho\!\left[-4\,T + \left(4 + \frac{2}{m}\right)\mathrm{sym}_3(h \otimes I) - \frac{2m}{\sqrt{n}}\,u^{\otimes 3}\right].
```

For $`n \ge 3`$, the trace-free multiplication $`T_\ast`$ on $`J_0`$ is nonzero, so $`\{T, \mathrm{sym}_3(h\otimes I), u^{\otimes 3}\}`$ are linearly independent; vanishing of the tangential gradient therefore forces $`c_r = 0`$ and $`c_s = \frac{1}{2m(m-1)}`$. At $n = 2$ (spin factors $`\mathrm{Spin}(d)`$, $`T_\ast = 0`$), we have the relation $`\frac{m}{\sqrt{2}}u^{\otimes 3} = \frac{3}{2}\mathrm{sym}_3(h\otimes I) - \frac{m}{2}T`$, which collapses the $`u^{\otimes 3}`$ term into the other two and makes every `Spin(d)` critical along the full ray $`4 c_s(m-1) + c_r\bigl(1 + \frac{2}{m}\bigr) = \frac{2}{m}`$, i.e., $`\gamma / \gamma_{\mathrm{std}} = \frac{3}{2}\,\alpha / \alpha_{\mathrm{std}}`$.

---

## Appendix B: Highest-weight eigenvalue for rank $`n \ge 3`$

Assume $`n \ge 3`$ (so $`T_\ast \neq 0`$). Write $`x \circ y = \frac{1}{\sqrt{n}}\langle x,y\rangle u + x * y`$ on $`J_0`$, with cubic tensor $`T_\ast`$, $`\sum_{i \in J_0} L_{e_i}^2 = \kappa I_{J_0}`$, and $`\kappa = \lambda_G - \frac{2}{n} = \frac{(n-2)(\beta n + 4)}{4n}`$. Consider any trace-deformed tensor $T(a, b, c)$ with $`u \star u = bu`$, $`u \star x = ax`$, $`x \star y = a\langle x,y\rangle u + c(x * y)`$, $`c \neq 0`$, that is stationary in $c$ for the constrained Lagrangian $`\mathcal{L}_{\alpha,\gamma}(T) - \frac{\lambda_{\mathrm{rad}}}{2}\lVert T\rVert_F^2`$ (where $`\nabla\mathcal{L}_{\alpha,\gamma}(T) = \lambda_{\mathrm{rad}} T`$, so $`\lambda_{\mathrm{rad}} = 4\mathcal{L}_{\alpha,\gamma}(T)/\lVert T\rVert_F^2`$ by homogeneity when $T$ is sphere-critical). Note that the unnormalized operator $`D^2\mathcal{L}_{\alpha,\gamma}(T) - \lambda_{\mathrm{rad}} I`$ equals $`\lVert T\rVert_F^2`$ times the Riemannian Hessian at $`\hat{T} = T / \lVert T\rVert_F`$.

**1. Lagrange multiplier from the $c$-equation.** In $`\mathcal{L}_{\alpha,\gamma}(a,b,c) = I_1 - I_2 + c_r\lVert R\rVert_F^2 + c_s s^2`$, the quantities $`G_{uu}`$, $B$, and $`\lVert h\rVert^2`$ do not depend on $c$, while $`\lVert T\rVert_F^2 = b^2 + 3(m-1)a^2 + c^2\lVert T_\ast\rVert_F^2`$, $`G_{J_0} = 2a^2 + c^2\kappa`$, $`R_{J_0} = B_{J_0} - G_{J_0}`$, $`\lVert T_\ast\rVert_F^2 = (m-1)\kappa > 0`$, and the $c$-dependent part of $`I_2`$ is $`6 a^2 c^2 \lVert T_\ast\rVert_F^2 + c^4 I_2(T_\ast)`$ (1- and 3-edge $u$-labellings of $`K_4`$ vanish). Differentiating $`\mathcal{L}_{\alpha,\gamma} - \frac{\lambda_{\mathrm{rad}}}{2}\lVert T\rVert_F^2`$ with respect to $`c^2`$, setting to zero, and multiplying by $`2 / \lVert T_\ast\rVert_F^2`$ gives

```math
\lambda_{\mathrm{rad}} = 4 G_{J_0} - 12 a^2 - 4 c^2 \frac{I_2(T_\ast)}{\lVert T_\ast\rVert_F^2} - 4 c_r R_{J_0} - 4 c_s s.
```

Evaluating at undeformed Jordan ($`a = b = \frac{1}{\sqrt{n}}`$, $c = 1$, $`c_r = 0`$, $`c_s = \frac{1}{2m(m-1)}`$, $`\lambda_{\mathrm{rad}} = \frac{2(m-1)\rho}{m}`$, $`s = (m-1)\rho`$) determines the $`T_\ast`$ ratio:

```math
4\frac{I_2(T_\ast)}{\lVert T_\ast\rVert_F^2} = 4\lambda_G - \frac{12}{n} - 2\rho = 4 + \beta(n - 2) - \frac{12}{n} - \frac{\beta n}{2}.
```

**2. Exact eigenvector and eigenvalue.** Extend $`\langle\cdot,\cdot\rangle`$ complex-*bilinearly* to $`J^{\mathbb{C}}`$. Pick two orthogonal primitive idempotents $`p_1, p_2 \in J`$ and a unit vector $`f \in J_{12}`$ (so $`f \circ f = \frac{1}{2}(p_1 + p_2)`$), and set $`z = \frac{1}{2}(p_1 - p_2 + i\sqrt{2}\,f) \in J_0^{\mathbb{C}}`$. Then $`\langle z, z\rangle = 0`$, $`\langle z, \bar z\rangle = 1`$, $`z \circ z = 0`$ (hence $`z \star z = 0`$), and $`z \circ \bar z = \frac{1}{2}(p_1 + p_2)`$ is real with trace-free squared norm $`\lVert z * \bar z\rVert^2 = \frac{1}{2} - \frac{1}{n} = \frac{n-2}{2n}`$, so $`\lVert z \star \bar z\rVert^2 = a^2 + c^2\frac{n-2}{2n}`$.

In the Peirce decomposition relative to a Jordan frame containing $`p_1, p_2`$, the deformed multiplication operator $`M_z^\star`$ obeys $`(M_z^\star)^2 = \lVert z \star \bar z\rVert^2 (z \otimes z)`$: it annihilates $u, z, e_{12} = p_1 + p_2 - \frac{2}{n}e$ (after at most one step since $`z \star z = 0`$), annihilates $`J_{12} \cap f^\perp`$ and $`J_{rs}`$ ($`r, s \ge 3`$) in one step, annihilates $`J_{1r} \oplus J_{2r}`$ in two steps (since $`M_{p_1-p_2} = \pm\frac{1}{2}`$ anticommutes with $`M_f`$ and $`M_f^2 = \frac{1}{8}I`$ there), and sends $`\bar z \mapsto z \star \bar z \mapsto \bigl(a^2 + c^2\frac{n-2}{2n}\bigr)z`$. Consequently, $`(P^\top (z^{\otimes 3})_{(2)})_{adf} = z_f ((M_z^\star)^2)_{ad} = \lVert z \star \bar z\rVert^2 (z^{\otimes 3})_{adf}`$.

Set the real unit-norm mode $`V = \frac{1}{\sqrt{2}}(z^{\otimes 3} + \bar z^{\otimes 3}) \in \mathrm{Sym}^3(J_0)`$. Because $V$ sits in $`J_0`$ with $`\langle z, z\rangle = 0`$ and $`z \star z = 0`$, we have $`T_{(1)} V_{(1)}^\top = 0`$ (so $V$ is orthogonal to the $`\mathfrak{so}(m)`$ orbit and $`dG[V] = 0`$), $`V \perp T`$, $`dh[V] = 0`$, $`dB[V] = 0`$, $`dR[V] = 0`$, and $`ds[V] = 0`$. Applying the exact Hessian terms directly to $V$ gives:

- $`D^2 I_1(T)[V] = 4 G_{J_0} V`$,
- $`-D^2 I_2(T)[V] = -12\,\mathrm{sym}_3(P^\top V_{(2)}) = -12\lVert z \star \bar z\rVert^2 V = -\bigl(12 a^2 + 6 c^2\frac{n-2}{n}\bigr) V`$,
- $`D^2(c_r\lVert R\rVert_F^2)(T)[V] = -4 c_r R_{J_0} V`$ and $`D^2(c_s s^2)(T)[V] = -4 c_s s\, V`$.

Hence $V$ is an exact normal eigenvector of $`D^2\mathcal{L}_{\alpha,\gamma}(T) - \lambda_{\mathrm{rad}} I`$, and subtracting $`\lambda_{\mathrm{rad}}`$ cancels $`4 G_{J_0}`$, $`-12 a^2`$, $`-4 c_r R_{J_0}`$, and $`-4 c_s s`$ identically:

```math
\bigl(D^2\mathcal{L}_{\alpha,\gamma}(T) - \lambda_{\mathrm{rad}} I\bigr) V = c^2\!\left(4\frac{I_2(T_\ast)}{\lVert T_\ast\rVert_F^2} - 6\frac{n-2}{n}\right) V = \frac{\beta c^2}{2}\!\left(n - 4 - \frac{4}{\beta}\right) V.
```

*(The same cancellation holds on fixed-$`\lVert h\rVert^2`$ or fixed-$`\mathrm{Ric}_0`$ slices: $`dh[V] = dR[V] = 0`$ keeps $`V`$ tangent to the slice, and an $`\mathrm{Aut}(J)`$-invariant traceless multiplier $`\Lambda = \mu_R(I - m u\otimes u)`$ adds $`-2\mu_R`$ to both $`D^2\langle\Lambda, R\rangle[V]`$ (since $`R_{J_0} = B_{J_0} - G_{J_0}`$) and $`\lambda_{\mathrm{rad}}`$, so it cancels identically. For $`n = 2`$ spin factors at $`a = b = \frac{1}{\sqrt{2}}`$, $`c_r = \frac{2(k-1)}{m-2}`$, $`c_s = \frac{3k-2}{2m(m-1)} - \frac{c_r}{m}`$, evaluating $`4 G_{J_0} - 12 a^2 - 4 c_r R_{J_0} - 4 c_s s - \lambda_{\mathrm{rad}}`$ directly gives $`-k(\beta + 2)`$.)*

---

## Appendix C: Asymptotic derivation of the large-$`n`$ fold

Fix $`\beta \in \{1, 2, 4\}`$, $`a_m = \alpha / \alpha_{\mathrm{std}}`$, and $`g_m = m(m - 1)\gamma`$, with $`d = m - 1 = \frac{\beta}{2}n^2(1 + O(n^{-1}))`$ and $`\kappa = \frac{\beta}{4}n(1 + O(n^{-1}))`$. On the trace-deformed family $T(a, b, 1)$ with $`c_4 = d\kappa^2 - I_2(T_\ast) = \frac{1}{2}d\kappa^2(1 + O(n^{-1}))`$, substitute the scaling

```math
a = x\sqrt{\frac{\kappa}{d}}, \qquad b = z\sqrt{\kappa}, \qquad u = x^2.
```

Then $`I_0 = d\kappa\bigl(1 + (3u + z^2)/d\bigr)`$, so $`I_0^{-2} = (d\kappa)^{-2}\bigl(1 - (6u + 2z^2)/d + O(d^{-2})\bigr)`$, and $`h^2 = (b + da)^2 / I_0 = u + O(n^{-1})`$. Expanding each piece of $`\mathcal{L}_{\alpha,\gamma}(a, b, 1) / I_0^2`$ past the constant $`c_4 / (d^2\kappa^2)`$ (using $`1/\sqrt{d} = O(n^{-1})`$):

- Standard energy $`L_0 / I_0^2`$: contributes $`d^{-2}\bigl[u^2 - 2u + 2uz^2 - (3u + z^2)\bigr] = d^{-2}\bigl[u^2 - 5u + (2u - 1)z^2\bigr]`$ plus $`O(d^{-2}n^{-1})`$.
- Ricci term $`c_r(R_{uu}^2 + d R_{xx}^2)/I_0^2`$: since $`c_r = 2(a_m - 1)/d + O(d^{-2})`$, $`R_{uu} = \sqrt{d}\kappa x z + O(\kappa)`$, and $`R_{xx} = \kappa(u - 1) + O(\kappa/\sqrt{d})`$, it contributes $`2(a_m - 1)d^{-2}\bigl[(u - 1)^2 + uz^2\bigr] + O(d^{-2}n^{-1})`$.
- Scalar term $`c_s s^2 / I_0^2`$: since $`c_s = d^{-2}(g_m + 1 - 2a_m) + O(d^{-3})`$ and $`s = d\kappa(u - 1)(1 + O(n^{-1}))`$, it contributes $`(g_m + 1 - 2a_m)d^{-2}(u - 1)^2 + O(d^{-2}n^{-1})`$.

Summing all three, $`a_m`$ drops out of the $`(u - 1)^2`$ coefficient completely:

```math
\frac{\mathcal{L}_{\alpha,\gamma}(a, b, 1)}{\lVert T(a, b, 1)\rVert_F^4} = \frac{c_4}{d^2\kappa^2} + \frac{1}{d^2}\Bigl[g_m u^2 - (2g_m + 3)u + (g_m - 1) + (2a_m u - 1)z^2\Bigr] + O\!\left(\frac{1}{d^2 n}\right).
```

At leading order, stationarity in $u$ at $z = 0$ pins $`u = h_c^2 = 1 + \frac{3}{2g_m}`$ (independent of both $`a_m`$ and $`\beta`$), and the quadratic curvature in $z$ changes sign at $`2 a_m u = 1`$, i.e., $`a_m = \frac{g_m}{2g_m + 3}`$. At finite $n$, the subleading $`O(d^{-2}n^{-1})`$ linear-in-$`z`$ terms unfold this pitchfork into the saddle-node curve plotted in Figure 3A.
