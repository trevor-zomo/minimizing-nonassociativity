# When Non-Associativity Freezes: Euclidean Jordan Thresholds, Conformal Lifts, and Cusp Closure

*Twelve Lean 4 theorems, four short derivation appendices, a mode-crossing ambush at dimension 105, a subtle software bug, symmetry-broken traceless Jordan minima that refute our first two conjectures, and a negative bilinear-MLP probe.*

> **How this started:** This came out of an exploratory, AI-assisted session combining Python experiments with Lean 4 around a basic question in representation: when we encode systems in continuous vector spaces, when does a coupled algebraic rule stop factoring back into independent scalar switches?
>
> Symmetric matrices (two-way interactions) always diagonalize into independent modes; three-way interactions don't. Reducing the question to a single polynomial on symmetric 3-tensors surfaced a sharp lower bound, formalized here in Lean 4, a dimensional shift starting at dimension 45 under the standard energy where Euclidean Jordan algebras lock into locally stable basins, and (after exploiting conformal invariance of the Weyl tensor) a second family of symmetry-broken, near-unitized traceless Jordan minima starting at dimension 44 at low traceless-Ricci weight and dimensions 48, 54, 63, and 65 under the standard energy.
>
> *Scope:* Results below are separated into kernel-checked Lean 4 proofs, short analytic derivations, numerical sweeps, refuted and revised conjectures, and negative tests (including a bilinear-MLP probe), with Fox (`arXiv:2004.12343v2` and `arXiv:2211.01073v4`) noted as the closest prior work.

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

Wait until the dimension reaches $m = 45$, though, and something unexpected locks in. A slightly *trace-deformed* copy of the $`9 \times 9`$ real symmetric Jordan algebra $`\mathrm{Sym}(9, \mathbb{R})`$ freezes into a **strict Morse-Bott local minimum** of $`\mathcal{L}(T)`$ at strictly positive curvature, surrounded by an energy barrier in every normal direction. Bumping only the scalar-curvature weight from $`1`$ to $`\frac{3}{2}`$ of its standard value turns **literal, undeformed** simple Euclidean Jordan algebras ($`X \circ Y = \frac{1}{2}(XY + YX)`$) into exact critical points across all five Jordan-von Neumann-Wigner (JNW) families, with strict local minima past the rank threshold $`n_\star(\beta) = 4 + 4/\beta`$.

At first glance, those unital Jordan algebras looked like the whole story (and dialing down the traceless-Ricci weight $`\alpha`$ appeared to erase them altogether). Both guesses turned out to be false. Because the Weyl tensor $W(T)$ is strictly invariant under conformal trace shifts $`T \mapsto T + 3\sigma\,\mathrm{sym}_3(w \otimes I)`$, the *traceless* Jordan algebra $`J_n(\mathbb{F}_\beta)_0`$ spawns a second family of symmetry-broken, near-unitized strict Morse-Bott minima $`J_n(\mathbb{F}_\beta)_0^{\mathrm{def}}`$: at arbitrarily small $`\alpha > 0`$ starting at $m = 44$, and under **both** standard $`\mathcal{L}`$ and shifted $`\mathcal{L}_\star`$ across $`\mathbb{R}`$, $`\mathbb{C}`$, and $`\mathbb{H}`$ at $`m = 48, 54, 63, 65`$.

This post documents what happened when we tried to break every piece of that picture. Several clean intuitions (including our own first two conjectures) failed on contact with code or exact algebra; what survived is compact, explicit, and reproducible.

---

## 1. One tensor, three dictionaries (and a Lean 4 foundation)

Because $T$ is totally symmetric, the algebraic curvature tensor $`R_{lijk} = ([M_j, M_k] e_i)_l`$ obeys the algebraic Bianchi and pair symmetries identically. The same object sits at the junction of several established literatures:

- **Tensor optimization:** Boralevi, Draisma, Horobeț, and Robeva (2017) study how the ODECO variety behind orthogonal symmetric tensor decomposition (and related latent-variable/ICA estimators) is cut out by the commutativity equations $`[M_a, M_b] = 0`$. Spurious local minima of $`\mathcal{L}(T)`$ refute global benignness of this basis-free objective.
- **Nonassociative metrized algebras:** Vladimir Tkachev and Daniel J. F. Fox have built a systematic geometric theory of commutative metrized nonassociative algebras via curvature tensors, axial/Jordan algebras, and cubic minimal cones. Checking the full arXiv LaTeX sources of Fox's two closest articles places our algebraic base squarely in his framework: `arXiv:2004.12343v2` (*Commutative algebras with nondegenerate invariant trace form and trace-free multiplication endomorphisms*) already defines the Ricci form $`\rho(x, y) = \mathrm{tr}\,L(x \star y) - \mathrm{tr}(L(x)L(y))`$ (our $`R = M_h - G`$), exact (harmonic) and Killing-Einstein algebras, the trace-free conformal nonassociativity tensor $`\omega_{ijkl}`$ (our $W$), intrinsic unitalization, and simplicial rigidity for exact real projectively associative algebras with positive-definite Killing form (Section 6, Theorem `confassclassificationtheorem`), plus a dimension-raising conformal extension $`n \to n + 1`$ (Section 10, Lemma `confextensionlemma`). Its companion `arXiv:2211.01073v4` (*Sectional nonassociativity of metrized algebras*, *Ann. Mat. Pura Appl.* 203, 2024) develops general curvature pair/Bianchi symmetries (`Lemma 4.2`), pointwise sectional nonassociativity and the Norton inequality, the 3D constant-sectional-nonassociativity family $`\mathscr{U}_\epsilon`$ (`Example 5.6`, whose $`\epsilon = 0`$ case rescales our `m = 3` Lorentzian twin), trace-form normalization (`Lemma 6.2`), and sharp sectional bounds $`0 \le \mathscr{K} \le n/2`$ on Hermitian matrices over real Hurwitz algebras (`Theorem 6.3`). At a single point, $`[M_a, M_b] = 0`$ is also the WDVV associativity equation.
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

We formalized this splitting, five base consequences below, and six additional Appendix D conformal-invariance theorems (twelve headline theorems total) in Lean 4 (`v4.36.0` + Mathlib) under [`lean/Statement.lean`](lean/Statement.lean), verified locally by `lake build && lake env lean Audit.lean` with zero `sorry`, strictly the standard axioms `[propext, Classical.choice, Quot.sound]`, and four explicit non-vacuity and ablation witnesses:

1. `main_weyl_ricci_scalar`: the exact three-term decomposition above for every $`m \ge 3`$.
2. `main_dim_two_identity_and_bounds`: for $m = 2$, $`\mathcal{L}(T) = \frac{1}{2}(\lVert T\rVert_F^2 - \lVert h\rVert^2)^2`$, bounded above by $`\frac{1}{2}\lVert T\rVert_F^4`$ overall and by $`\frac{1}{18}\lVert T\rVert_F^4`$ on the sector $`\lVert h\rVert^2 \ge \lVert T\rVert_F^2`$ (attained at $`\lVert h\rVert^2 / \lVert T\rVert_F^2 = 4/3`$; the univariate Gaussian $`\mathcal{N}(\mu, \sigma^2)`$ sits in the interior of this sector at $`\lVert h\rVert_g^2 / \lVert C\rVert_g^2 = 9/7`$, giving $`\mathcal{L} / \lVert C\rVert_g^4 = 2/49`$; the Lean theorem proves the upper bounds, not attainment of $`1/18`$).
3. `main_harmonic_bounds`: whenever $T$ is harmonic ($`h = 0`$, $`m \ge 2`$), $`\mathcal{L}(T) \ge \frac{1}{m-1}\lVert G\rVert_F^2 \ge \frac{1}{m(m-1)}\lVert T\rVert_F^4`$.
4. `main_simplex_attainment`: the centered regular $m$-simplex cubic attains exact equality.
5. `main_harmonic_rigidity`: **only** positive scalar multiples of centered regular $m$-simplex cubics attain the harmonic floor (the companion audited lemma `HarmonicCubic.liftTensor_comm_zero` records the flat ODECO lift to $`\mathbb{R}^{m+1}`$).
6. `main_lorentzian_twin`: for every $`m \ge 2`$, $`2x_0^3 + 3x_0 \sum_{i \ge 1} x_i^2`$ has constant curvature with $`\lVert h\rVert^2 > \lVert T\rVert_F^2`$ and hits the scalar-gap bound with $`W = \mathrm{Ric}_0 = 0`$.

*(Prior-art scope: Fox `arXiv:2004.12343v2` Theorem `confassclassificationtheorem` directly anticipates the algebraic rigidity core of `main_harmonic_rigidity` and the intrinsic unitalization lift `HarmonicCubic.liftTensor_comm_zero`, and `arXiv:2211.01073v4` Example 5.6 gives the `m = 3` rescaling of `main_lorentzian_twin`, so we treat `lean/` as a machine-checked base pairing classical Singer-Thorpe estimates with Fox's rigidity picture rather than a novelty claim on individual curvature identities. Neither full source studies the spherical variational functionals $`\mathcal{L}`$ / $`\mathcal{L}_{\alpha,\gamma}`$, critical points under $`\mathcal{L}_\star`$, Hessians, or our `m = 44..65` traps. Other Fox papers such as `arXiv:1905.00071`, `arXiv:1901.04012`, `arXiv:2410.14267`, `arXiv:2606.27496`, and `arXiv:2610.11800` were inspected via search summaries only.)*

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

## 5. Conformal shift invariance, traceless Jordan minima, and cusp closure

After Section 4, it was tempting to make two clean conjectures:

1. **Initial Conjecture 1 (unital-EJA uniqueness):** the only strict Morse-Bott local minima are (a) under $`\mathcal{L}_\star`$, ODECO and undeformed simple Euclidean Jordan algebras with $`n > 4 + 4/\beta`$, and (b) under standard $`\mathcal{L}`$, ODECO and balanced orthogonal direct sums of trace-deformed simple Euclidean Jordan algebras with $`n_r > 4 + 4/\beta`$.
2. **Initial Conjecture 2 (low-$`\alpha`$ ODECO benignness):** for $`0 < \alpha < \frac{1}{5}\alpha_{\mathrm{std}}`$ and $`\gamma = \gamma_{\mathrm{std}}`$, below every unital Jordan fold and ambient instability, $`\mathcal{L}_{\alpha,\gamma}`$ has no spurious local minima in any dimension $m$.

**Both conjectures (1a, 1b, and 2) are false.** The mechanism is a three-line conformal symmetry of the Weyl tensor ([Appendix D](#appendix-d-conformal-weyl-invariance-and-the-ricci-selection-law), verified in [`algebra_phases/traceless_conformal.py`](algebra_phases/traceless_conformal.py), [`data/traceless_conformal_results.json`](data/traceless_conformal_results.json)):

**1. Conformal Weyl invariance and the $`\alpha = 0`$ lift.** For *any* symmetric 3-tensor $`T \in \mathrm{Sym}^3(\mathbb{R}^m)`$, vector $`w \in \mathbb{R}^m`$, and scalar $`\sigma \in \mathbb{R}`$, shifting $`T_\sigma = T + 3\sigma\,\mathrm{sym}_3(w \otimes I)`$ alters the algebraic curvature tensor solely by a Kulkarni-Nomizu product with $I$. Because the Weyl tensor $W$ projects orthogonally onto the kernel of Ricci contraction, for every $`m \ge 3`$ (trivially $`W \equiv 0`$ at $m = 3$, nontrivial for $`m \ge 4`$)

```math
W\bigl(T + 3\sigma\,\mathrm{sym}_3(w \otimes I)\bigr) = W(T)
```

identically (verified to max relative error $`3.64 \times 10^{-15}`$ at $`m = 4, 6, 10, 15`$), so $`W(T) = W(T_\circ)`$ sees only the harmonic projection $`T_\circ = T - \frac{3}{m+2}\mathrm{sym}_3(h \otimes I)`$. Splitting any unit tensor as $`T(u, w) = \sqrt{u}\,T_0 + \sqrt{1 - u}\,W_w`$, where $`T_0 \in S(\mathcal{H}^3(\mathbb{R}^m))`$ is unit harmonic with $`W_0 := \frac{1}{2}\lVert W(T_0)\rVert_F^2 > 0`$ and $`W_w := \sqrt{\frac{3}{m+2}}\,\mathrm{sym}_3(w \otimes I)`$ ($`\lVert w\rVert = 1`$, $`k := \frac{m+2}{3}`$, $`u_0 := \frac{m-1}{m+2}`$), turns $`\mathcal{L}_{0,\gamma}`$ into a strictly convex quadratic in $u$ independent of $w$:

```math
\mathcal{L}_{0,\gamma}\bigl(T(u, w)\bigr) = W_0\,u^2 + \gamma k^2 (u - u_0)^2, \qquad u_\star(\gamma) = \frac{\gamma k^2}{W_0 + \gamma k^2}\,u_0 \in (0, u_0).
```

Hence at $`\alpha = 0`$ and **every** $`\gamma > 0`$, any non-Weyl-flat local minimum $`T_0`$ of $`\frac{1}{2}\lVert W\rVert_F^2`$ on the harmonic sphere lifts to a sphere $`S^{m-1}`$ of degenerate minima at $`\lVert h_\star\rVert^2 = 1 + \frac{(k-1)W_0}{W_0 + \gamma k^2} > 1`$.

**2. Symmetry-breaking $`\mathrm{Ric}_0`$ selection of the $`(n - 1, 1)`$ spike.** Turning on infinitesimal $`\alpha > 0`$ breaks the $`S^{m-1}`$ degeneracy by minimizing $`\lVert \mathrm{Ric}_0(T(u_\star(\gamma), w))\rVert_F^2`$. On any unit harmonic Einstein cubic $`T_0`$ ($`h = 0`$, $`G = \frac{1}{m}I`$), Appendix D derives the exact matrix and norm laws (verified to $`7.21 \times 10^{-16}`$ on $`\mathrm{Sym}_0(9, \mathbb{R})`$, $m = 44$):

```math
\mathrm{Ric}_0\bigl(c T_0 + 3\sigma\,\mathrm{sym}_3(w \otimes I)\bigr) = (m - 2)\sigma\!\left[c M_w + \sigma\!\left(w w^\top - \tfrac{1}{m}I\right)\right],
```

```math
\lVert \mathrm{Ric}_0\rVert_F^2 = (m - 2)^2\sigma^2\!\left(\frac{c^2}{m} + \sigma^2\frac{m-1}{m} + 2c\sigma\,T_0(w, w, w)\right).
```

When $`T_0`$ is the normalized trace-free part $`J_n(\mathbb{F}_\beta)_0`$ of a simple Euclidean Jordan algebra ($`m = \dim J_n(\mathbb{F}_\beta) - 1`$), $`T_0(w, w, w)`$ is a positive multiple of $`\mathrm{tr}_J(w^3)`$. By the spectral theorem and a two-line second-variation check (Appendix D), for $`c\sigma > 0`$ the **unique** Morse-Bott minimizer on $`S(J_n(\mathbb{F}_\beta)_0)`$ is the rank-1-spike matrix $`w_\star = \mathrm{diag}(1, \dots, 1, -(n - 1)) / \sqrt{n(n - 1)}`$ (on `Sym₀(9, ℝ)` at $`u_0`$, $`\lVert \mathrm{Ric}_0\rVert_F^2`$ steps strictly downward from `0.020837` at `(1, 8)` to `0.015355` at `(8, 1)`). Every intermediate split $`(n - k, k)`$ with $`2 \le k \le n - 2`$ is strictly a saddle. The spike splits $`J_n(\mathbb{F}_\beta)_0 = \mathbb{R} w_\star \oplus \mathbb{F}_\beta^{n-1} \oplus J_{n-1}(\mathbb{F}_\beta)_0`$ and breaks symmetry from $`\mathrm{Aut}(J_n)`$ to the stabilizer of a primitive idempotent: $`O(n - 1)`$ ($`\mathbb{R}`$), $`S(U(n - 1) \times U(1))/\mathbb{Z}_n`$ ($`\mathbb{C}`$, dimension $`(n - 1)^2`$), or $`\mathrm{Sp}(n - 1)\cdot\mathrm{Sp}(1)`$ ($`\mathbb{H}`$, dimension $`(n - 1)(2n - 1) + 3`$). Notice that flipping the sign of $`\sigma`$ gives the exact same tensor with $`-w_\star`$.

**3. Low-$`\alpha`$ refutation of Conjecture 2 (starting at $m = 44$).** Full ambient `FastSphereHessian` checks confirm that these rank-1-spike conformal lifts immediately become strict Morse-Bott local minima at small $`\alpha > 0`$ across all three classical Hurwitz families, starting one dimension below `Sym(9, ℝ)` at **`Sym₀(9, ℝ)` ($`m = 44`$, $`D = 15{,}180`$)**, both at $`\gamma = \gamma_{\mathrm{std}}`$ ($`g_m = 1`$) and at $`\gamma = 1.0`$ ($`g_m = m(m - 1)`$, $`h^2 \approx 1.001`$):

| Algebra (`m`, `aut`) | $`\alpha / \alpha_{\mathrm{std}}`$ | $`g_m = m(m - 1)\gamma`$ | $`\mathcal{L}_{\alpha,\gamma}`$ | $`\mathcal{L}_{\mathrm{std}}`$ | $`\lVert g_R\rVert`$ | $`\lVert h\rVert^2`$ | Ambient $`\lambda_{\min}`$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Sym₀(9, ℝ)` (`44`, `28`) | `0.001` | `1.0` | `0.008525` | `0.009862` | `4.8e-17` | `2.1247` | `+2.26e-5` |
| `Sym₀(9, ℝ)` (`44`, `28`) | `0.004` | `1.0` | `0.008529` | `0.009834` | `5.0e-17` | `2.1235` | `+9.25e-5` |
| `Sym₀(9, ℝ)` (`44`, `28`) | `0.010` | `1892.0` | `0.009256` | `0.009963` | `1.8e-14` | `1.0006` | `+1.172e-4` |
| `Sym₀(9, ℝ)` (`44`, `28`) | `0.016` | `1892.0` | `0.009261` | `0.009952` | `2.4e-14` | `1.0006` | `+1.918e-4` |
| `Herm₀(7, ℂ)` (`48`, `36`) | `0.002` | `1.0` | `0.009536` | `0.010851` | `6.5e-17` | `2.3719` | `+4.07e-5` |
| `Herm₀(7, ℂ)` (`48`, `36`) | `0.020` | `2256.0` | `0.010461` | `0.011072` | `9.9e-15` | `1.0007` | `+1.891e-4` |
| `Herm₀(6, ℍ)` (`65`, `58`) | `0.002` | `1.0` | `0.008579` | `0.009484` | `2.1e-12` | `2.6714` | `+2.58e-5` |

Consistent with first-order degenerate perturbation theory along $`S^{m-1}`$, the lowest normal eigenvalue grows linearly in $`\alpha`$ (`+2.26e-5` to `+9.25e-5` on `Sym₀(9, ℝ)` as $`\alpha / \alpha_{\mathrm{std}}`$ quadruples from `0.001` to `0.004`). Thus lowering $`\alpha`$ removes the *unital* `Sym(9, ℝ)` basin (Section 4), yet simultaneously spawns stable conformal-lift traps at $`\alpha \ll \alpha_{\mathrm{std}}`$ for every $`\gamma > 0`$.

**4. Full-ambient refutation of Conjecture 1(a) and 1(b) under standard $`\mathcal{L}`$ and $`\mathcal{L}_\star`$.** The same 5-dimensional $`\mathrm{Aut}(J_{n-1}(\mathbb{F}_\beta))`$-invariant slice of $`\mathrm{Sym}^3(J_n(\mathbb{F}_\beta)_0)`$ (parameters $`(x, y, z, p, q)`$ for $`w_\star^3`$, $`w_\star v^2`$, $`w_\star s^2`$, $`v^2 s`$, and $`s^3`$) also carries a *right-hand* near-unitized branch at $`\alpha = \alpha_{\mathrm{std}}`$, denoted $`J_n(\mathbb{F}_\beta)_0^{\mathrm{def}}`$. Here $`y \approx z`$ have the same sign and $`p/q \approx 1.05\text{--}1.10`$, so $`w_\star`$ behaves like an approximate emergent identity appended onto the traceless Jordan product without restoring full $`\mathrm{Aut}(J_n)`$ symmetry. Full ambient `FastSphereHessian` checks establish **strict Morse-Bott local minima across all three Hurwitz algebras under standard $`\mathcal{L}`$ (and on all three lowest-rank winners under shifted $`\mathcal{L}_\star`$):**

| Family ($`J_n(\mathbb{F}_\beta)_0^{\mathrm{def}}`$) | $m$ | $D$ | $`\mathcal{L}_{\mathrm{std}}`$ | $`\lVert g_R\rVert`$ | $`\lVert h\rVert^2`$ | $`J_{\mathrm{rms}}`$ | `aut` | $`\lambda_{\min}`$ ($`\mathcal{L}_{\mathrm{std}}`$) | $`\lambda_{\min}`$ ($`\mathcal{L}_\star`$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Sym₀(9, ℝ)` | `44` | `15,180` | `0.00868299` | `2.7e-16` | `2.1496` | `0.0912` | `28` | `-0.002216` (saddle) | not run |
| **`Sym₀(10, ℝ)`** | **`54`** | **`27,720`** | `0.00730452` | `4.0e-17` | `2.1863` | `0.0784` | `36` | **`+0.001627`** | **`+0.001664`** |
| `Herm₀(6, ℂ)` | `35` | `7,770` | `0.01290424` | `5.0e-17` | `2.3605` | `0.1119` | `25` | `-0.006666` (saddle) | not run |
| **`Herm₀(7, ℂ)`** | **`48`** | **`19,600`** | `0.00970013` | `2.3e-17` | `2.4010` | `0.1025` | `36` | **`+0.001752`** | **`+0.001805`** |
| **`Herm₀(8, ℂ)`** | **`63`** | **`43,680`** | `0.00752975` | `2.3e-17` | `2.4264` | `0.0775` | `49` | **`+0.003037`** | not run |
| `Herm₀(5, ℍ)` | `44` | `15,180` | `0.01292655` | `1.7e-15` | `2.7124` | `0.1044` | `39` | `-0.003452` (saddle) | not run |
| **`Herm₀(6, ℍ)`** | **`65`** | **`47,905`** | `0.00869698` | `1.5e-13` | `2.7000` | `0.0879` | `58` | **`+0.001956`** | **`+0.002017`** |

*(Under $`\mathcal{L}_\star`$, $`g_m = 1.5`$: `Herm₀(7, ℂ)` has $`E = 0.00999829`$, $`\lVert g_R\rVert = 4.5 \times 10^{-16}`$, $`h^2 = 1.9598`$; `Sym₀(10, ℝ)` has $`E = 0.00747181`$, $`\lVert g_R\rVert = 1.5 \times 10^{-16}`$, $`h^2 = 1.8069`$; `Herm₀(6, ℍ)` has $`E = 0.00893438`$, $`\lVert g_R\rVert = 3.5 \times 10^{-10}`$, $`h^2 = 2.1614`$.)*

These four standard-$`\mathcal{L}`$ minima (`m = 48, 54, 63, 65`) cannot be disguised unital EJAs or orthogonal direct sums of them: below dimension `70`, the only super-threshold simple EJA dimensions are `45, 49, 55, 64, 66` (and the smallest balanced sum of two is `45 + 45 = 90`, while adding an ODECO `ℝ` or zero-padding is unstable). All four are full rank (`min_G_eig = 0.01485..0.02002`, effective rank `r_G = 46.06..62.17`), Weyl-dominated with small but nonzero traceless Ricci energy (`f_W = 0.909..0.932`, `f_R = 0.0008..0.0013`), and strictly non-Jordan and non-power-associative (`power_assoc_def = 0.0829, 0.1030, 0.0939, 0.1088` across `m = 54, 48, 63, 65`). Notice also that under standard $`\mathcal{L}`$, `Sym(9, ℝ)^def` (`m = 45`) remains the *lowest* verified spurious minimum overall (`Sym₀(9, ℝ)` and `Herm₀(5, ℍ)` at `m = 44` are saddles at $`\alpha = \alpha_{\mathrm{std}}`$), whereas complex `Herm₀(7, ℂ)^def` (`m = 48`) and quaternionic `Herm₀(6, ℍ)^def` (`m = 65`) lock in one dimension *below* their unital parents (`49` and `66`).

Three additional full-ambient checks round out this branch:

- **Finite basins under L-BFGS-B kicks:** Taking a single fixed-seed random geodesic kick per angle $`\theta \in \{0.05, 0.15, 0.20, 0.25, 0.30\}`$ rad (seed equal to `m`, `gtol = 1e-10`) under standard $`\mathcal{L}`$ returned to the minimum at `0.05, 0.15` rad on `Herm₀(7, ℂ)` (escaping to ODECO, $`\mathcal{L} \le 2.0 \times 10^{-11}`$, at `0.20..0.30`), returned at `0.05..0.25` rad on `Sym₀(10, ℝ)` (escaping at `0.30`, $`\mathcal{L} = 1.4 \times 10^{-11}`$), and returned at all five angles `0.05..0.30` rad on `Herm₀(8, ℂ)` (`max |g_R| = 1.36e-9`). *(Single-direction kicks confirm nonzero capture radius, not multi-seed probabilities.)*
- **Secondary $`(n - 2, 2)`$ splits stay saddles under standard $`\mathcal{L}`$:** Optimizing the 7-dimensional $`O(n - 2) \times O(2)`$-invariant slice yields critical saddles at both `Sym₀(10, ℝ) (8, 2)` (`m = 54`, `L = 0.00735960`, `|g_R| = 6.0e-11`, `aut = 29`, `λ_min = -0.008917`) and `Sym₀(11, ℝ) (9, 2)` (`m = 65`, `L = 0.00626021`, `|g_R| = 2.8e-11`, `aut = 37`, `λ_min = -0.007203`).
- **High-$`\alpha`$, high-$`\gamma`$ ambient stability toward Ricci-flatness:** On `Sym₀(10, ℝ)^def` (`m = 54`), raising $`(\alpha / \alpha_{\mathrm{std}}, g_m)`$ through `(1, 100)`, `(50, 100)`, `(1, 2862)`, and `(50, 2862)` keeps the full ambient Hessian strictly positive (`λ_min = +0.001737, +0.001742, +0.001738, +0.001743`) while driving `f_R` down from `3.16e-3` to `4.94e-7` (at `g_m = 100`, `h² = 1.01269`) and from `3.23e-3` to `5.00e-7` (at `γ = 1.0`, `h² = 1.00044`), approaching a non-harmonic, near-Ricci-flat (`R ≈ 0, W ≠ 0`) algebra.

![New standard-L minima J_n(F_beta)_0^def at m=48..65, left-fold trajectories terminating in 5D cusp closure, and pinch ratio vs g_m](figures/05_conformal_cusp_and_traceless.png)

**5. Step-controlled 5D cusp closure ($`\beta \in \{1, 2\}`$).** At low super-threshold rank, the left conformal-lift branch ends in a saddle-node fold at small $`\alpha`$ (e.g., at $`g_m = 1`$, `0.00420× α_std` on `Sym₀(9, ℝ)` and `0.00726×` on `Herm₀(7, ℂ)`; at $`g_m = 10^4`$, `0.01744×` and `0.03596×`), separated by a gap from the right near-unitized branch. Writing the exact 5-variable reduced polynomial `red_energy_5d` on the $`\mathrm{Aut}(J_d(\mathbb{F}_\beta))`$-invariant slice ($`d = n - 1`$, cross-checked against full 3-tensor `loss_and_grad` to relative error $`1.69 \times 10^{-14}`$ at `m = 44, 48`) and tracing outward from the exact $`\alpha = 0`$ minimum with strict step-controlled complex-step Newton continuation (`700` log-spaced points on $`[10^{-4}, 2]`$ plus `79` points to $`10^4`$, rejecting any jump $`\lVert \Delta u\rVert > 0.02`$ and bisecting folds over 28 steps) reveals that the left fold climbs rapidly with $n$ and **annihilates with the right fold in a cusp** at a finite rank $`n_{\mathrm{cusp}}(g_m)`$ (Figure 5, Panels B and C):

| $`g_m = m(m - 1)\gamma`$ | `0.1` | `0.25` | `0.5` | `1` | `2` | `5` | `10` | `50` | `100` | `10^4` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $`\mathbb{R}`$ ($`\beta = 1`$) $`n_{\mathrm{cusp}}`$ (`m`) | `41` (`860`) | `30` (`464`) | `25` (`324`) | `23` (`275`) | `22` (`252`) | `21` (`230`) | `20` (`209`) | `20` (`209`) | `20` (`209`) | `20` (`209`) |
| $`\mathbb{R}`$ pinch $`\alpha / \alpha_{\mathrm{std}}`$ | `0.0496` | `0.1096` | `0.1851` | `0.2954` | `0.4209` | `0.5509` | `0.5914` | `0.6623` | `0.6718` | `0.6814` |
| $`\mathbb{C}`$ ($`\beta = 2`$) $`n_{\mathrm{cusp}}`$ (`m`) | `30` (`899`) | `23` (`528`) | `19` (`360`) | `17` (`288`) | `16` (`255`) | `16` (`255`) | `15` (`224`) | `15` (`224`) | `15` (`224`) | `15` (`224`) |
| $`\mathbb{C}`$ pinch $`\alpha / \alpha_{\mathrm{std}}`$ | `0.0489` | `0.1127` | `0.1877` | `0.2996` | `0.4209` | `0.5831` | `0.6259` | `0.7110` | `0.7211` | `0.7314` |
| Empirical ref. $`\frac{3g_m}{4g_m + 6}`$ | `0.0469` | `0.1071` | `0.1875` | `0.3000` | `0.4286` | `0.5769` | `0.6522` | `0.7282` | `0.7389` | `0.7499` |

*(At $`\alpha / \alpha_{\mathrm{std}} = 10^4, g_m = 10^4`$, the uninterrupted 5D branch ends at a non-harmonic, near-Ricci-flat point: `h² = 1.00014`, `‖Ric₀‖² = 1.94e-13`, `R₀ = 2.19e-7`, `½‖W‖² = 0.002189` for `β = 1, n = 20`; and `h² = 1.00015`, `‖Ric₀‖² = 2.04e-13`, `R₀ = 2.25e-7`, `½‖W‖² = 0.002248` for `β = 2, n = 15`. Two caveats apply: first, `3g_m / (4g_m + 6)` is purely an **empirical reference curve**, matching within `0.008` for `g_m ≤ 2` while sitting above the discrete `n_cusp` pinch at large `g_m`, by up to `0.0685` on `β = 1` at `g_m = 10^4`; second, the 5D continuation checks only the 4 in-slice tangent directions (`min_ev5 ≥ 1.24e-5`). Full off-slice ambient Hessian spectra across the pinch at `n ≥ n_cusp`, where `m ≥ 209` (`D ≥ 1,543,465`) for `ℝ` and `m ≥ 224` (`D ≥ 1,898,400`) for `ℂ`, have not yet been computed.)*

---

## 6. Revised open questions (and clear limits)

What holds up here belongs to nonassociative algebra, ODECO optimization, and information geometry. It is not a derivation of quantum mechanics (complex rank `2..6` systems including qubits and qutrits are all unstable here), and it does not speed up practical ODECO solvers (blind L-BFGS still misses these narrow basins cleanly in all 50 saved random starts). With Conjectures 1 and 2 refuted by $`J_n(\mathbb{F}_\beta)_0^{\mathrm{def}}`$, notice a striking remaining pattern: **every** known spurious strict local minimum of $`\mathcal{L}_{\alpha,\gamma}`$ still descends directly from the simple Euclidean Jordan algebras, either unital $`J_n(\mathbb{F}_\beta)`$ or conformal, rank-1-spike deformations of their traceless parts $`J_n(\mathbb{F}_\beta)_0`$. Four crisp open questions remain:

1. **Jordan-origin classification:** Are there *any* strict Morse-Bott local minima of standard $`\mathcal{L}`$ (or of the harmonic Weyl energy $`\frac{1}{2}\lVert W\rVert_F^2`$ on $`S(\mathcal{H}^3(\mathbb{R}^m))`$) that are not built from simple Euclidean Jordan algebras and their traceless conformal lifts, e.g., from non-Jordan Hsiang / Killing-Einstein cubics, exotic axial algebras, or Hamilton's exact Killing-Einstein algebra of metric Weyl curvature tensors (`arXiv:1901.04012`, highlighted in Fox `arXiv:2004.12343v2` Section 12.2)? *(Finite sweeps cannot rule out tiny-volume exotic islands, and `Triang T(n)` remaining negative past `n = 17` is empirical. Note that Fox's dimension-raising conformal extension `n → n + 1` in `arXiv:2004.12343v2` Lemma `confextensionlemma` cannot yield new harmonic or $`\mathcal{L}_{\alpha,\gamma}`$-critical points when $`W \neq 0`$; see Appendix D.1.)*
2. **Sharp dimension threshold for standard $`\mathcal{L}`$:** Does $m = 45$ (`Sym(9, ℝ)^def`) remain the smallest dimension in which standard $`\mathcal{L}`$ has a spurious local minimum, and does $m = 44$ (`Sym₀(9, ℝ)` conformal lift) remain the smallest dimension for $`\mathcal{L}_{\alpha,\gamma}`$ with $`\alpha, \gamma > 0`$?
3. **Full ambient stability past the cusp:** Above $`n_{\mathrm{cusp}}(g_m)`$ (`m ≥ 209` for $`\mathbb{R}`$, `m ≥ 224` for $`\mathbb{C}`$, and the analogous quaternionic curve for $`\beta = 4`$), does every off-slice ambient normal eigenvalue stay strictly positive all the way from $`\alpha = 0^+`$ through the pinch to the non-harmonic Ricci-flat limit $`\alpha, \gamma \to \infty`$? And what is the exact asymptotic formula for the cusp curve $`(n_{\mathrm{cusp}}(g_m), \alpha_{\mathrm{cusp}}(g_m))`$?
4. **All-$`n`$ Hessian positivity:** Can the remaining `Aut(J)` isotypic Hessian blocks of $`\mathcal{L}_\star`$ on undeformed $`J_n(\mathbb{F}_\beta)`$ (and of $`\frac{1}{2}\lVert W\rVert_F^2`$ on harmonic $`J_n(\mathbb{F}_\beta)_0`$) be proved strictly positive symbolically for every $`n > 4 + 4/\beta`$?

---

## 7. Negative test: do trained bilinear MLPs find Jordan algebras?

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

In the Peirce decomposition relative to a Jordan frame containing $`p_1, p_2`$, the deformed multiplication operator $`M_z^\star`$ obeys $`(M_z^\star)^2 = \lVert z \star \bar z\rVert^2 (z \otimes z)`$: it annihilates $`u, z, e_{12} = p_1 + p_2 - \frac{2}{n}e`$ (after at most one step since $`z \star z = 0`$), annihilates $`J_{12} \cap f^\perp`$ and $`J_{rs}`$ ($`r, s \ge 3`$) in one step, annihilates $`J_{1r} \oplus J_{2r}`$ in two steps (since $`M_{p_1-p_2} = \pm\frac{1}{2}`$ anticommutes with $`M_f`$ and $`M_f^2 = \frac{1}{8}I`$ there), and sends $`\bar z \mapsto z \star \bar z \mapsto \bigl(a^2 + c^2\frac{n-2}{2n}\bigr)z`$. Consequently, $`(P^\top (z^{\otimes 3})_{(2)})_{adf} = z_f ((M_z^\star)^2)_{ad} = \lVert z \star \bar z\rVert^2 (z^{\otimes 3})_{adf}`$.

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

---

## Appendix D: Conformal Weyl invariance and the Ricci selection law

*Lean 4 coverage:* The algebraic core of this appendix is formally proved with zero `sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` in [`lean/HarmonicCubic/ConformalDefs.lean`](lean/HarmonicCubic/ConformalDefs.lean) (frozen definitions), [`lean/HarmonicCubic/Conformal.lean`](lean/HarmonicCubic/Conformal.lean) (proofs), and [`lean/Statement.lean`](lean/Statement.lean) via `main_conformal_curv_and_weyl`, `main_weyl_eq_harmonicPart`, `main_alpha_zero_conformal_lift` (1D quadratic, $`\lVert h_\star\rVert^2 > 1`$, and strict unique minimizer $`u_\star`$ on $`[0, 1]`$; the $`W_0 > 0`$ branch is non-vacuous for $`m \ge 4`$), `main_ricci0_shift_law` (both the general matrix formula and the unit harmonic Einstein norm-squared formula), `main_rank_one_spike_minimizer` (sharp global minimum $`-(n - 2)/\sqrt{n(n - 1)}`$ of $`\sum \lambda_i^3`$ on traceless unit vectors in $`\mathbb{R}^n`$, $`n \ge 3`$, with exact equality iff `lam = rankOneSpike i₀`, proved directly from the sum-of-squares identity $`\sum (\lambda_i - a)^2(\lambda_i - b) = \sum \lambda_i^3 + (n - 2)/\sqrt{n(n - 1)} \ge 0`$), and `main_fox_conformal_extension_noncritical` (unit-normalized Fox conformal extension $`n \to n + 1`$ is harmonic Killing-Einstein, satisfies $`\lVert W(c T_p + s H_e)\rVert_F^2 = c^4 \lVert W(T_0)\rVert_F^2`$, and has two-sided directional derivative $`-2 c_F^3 s_F \lVert W(T_0)\rVert_F^2 < 0`$ along the unit harmonic great circle at $`\theta = 0`$ for every $`(\alpha, \gamma)`$ when $`\lVert W(T_0)\rVert_F^2 > 0`$, non-vacuous for $`n \ge 4`$). Three qualitative bridges remain short analytic arguments below rather than Lean theorems: monotonicity of the optimal value in $`W_0`$ and the ambient topological lift to an $`S^{m-1}`$ manifold of minima (Part 2), and invoking the Jordan spectral theorem together with the Peirce-decomposition Hessian to rule out intermediate splits $`2 \le k \le n - 2`$ as strict local saddles (Part 3).

Fix $`m \ge 3`$, an arbitrary tensor $`T \in \mathrm{Sym}^3(\mathbb{R}^m)`$ with multiplication matrices $`(M_a)_{bc} = T_{abc}`$ and trace vector $`h_a = \mathrm{tr}(M_a)`$, a vector $`w \in \mathbb{R}^m`$, and a scalar $`\sigma \in \mathbb{R}`$. Define the conformal trace shift

```math
T_\sigma := T + 3\sigma\,\mathrm{sym}_3(w \otimes I), \qquad (T_\sigma)_{abc} = T_{abc} + \sigma(w_a\delta_{bc} + w_b\delta_{ca} + w_c\delta_{ab}),
```

so that $`M'_a = M_a + \sigma(w_a I + w e_a^\top + e_a w^\top)`$ and $`h' = h + (m + 2)\sigma w`$.

**1. Exact curvature shift and invariance of $W$.** Write the algebraic curvature 4-tensor as $`R^{\mathrm{curv}}_{liab}(T) = ([M_a, M_b] e_i)_l`$, and for any symmetric matrix $A$ denote its Kulkarni-Nomizu product with $I$ by

```math
(A \odot_{\mathrm{KN}} I)_{liab} := A_{la}\delta_{ib} - A_{lb}\delta_{ia} - A_{ia}\delta_{lb} + A_{ib}\delta_{la}.
```

Expand $`[M'_a, M'_b]`$ in powers of $`\sigma`$ (using $`[w_a I, \cdot] = 0`$ and symmetry of $`M_a`$):

- *Order $`\sigma`$:* $`[M_a, w e_b^\top + e_b w^\top] = (M_a w) e_b^\top - e_b (M_a w)^\top + (M_a e_b) w^\top - w (M_a e_b)^\top`$. Because $T$ is totally symmetric, $`M_a e_b = M_b e_a`$, so the last two terms cancel when antisymmetrizing in $`(a, b)`$. Using $`(M_a w)_l = (M_w)_{la}`$, the $`(l, i)`$ entry of the commutator at order $`\sigma`$ is $`(M_w \odot_{\mathrm{KN}} I)_{liab}`$.
- *Order $`\sigma^2`$:* Expanding $`[w e_a^\top + e_a w^\top, w e_b^\top + e_b w^\top]`$ cancels the $`\delta_{ab} w w^\top`$ terms and yields $`\lVert w\rVert^2(e_a e_b^\top - e_b e_a^\top) + w_a(w e_b^\top - e_b w^\top) - w_b(w e_a^\top - e_a w^\top)`$, whose $`(l, i)`$ entry is $`\bigl((w w^\top + \tfrac{1}{2}\lVert w\rVert^2 I) \odot_{\mathrm{KN}} I\bigr)_{liab}`$.

Hence, for every $`T \in \mathrm{Sym}^3(\mathbb{R}^m)`$,

```math
R^{\mathrm{curv}}(T_\sigma) = R^{\mathrm{curv}}(T) + B_\sigma \odot_{\mathrm{KN}} I, \qquad B_\sigma := \sigma M_w + \sigma^2\!\left(w w^\top + \tfrac{1}{2}\lVert w\rVert^2 I\right).
```

In the Singer-Thorpe orthogonal decomposition for $`m \ge 4`$ (while $`W \equiv 0`$ trivially at $`m = 3`$), the Weyl component $W$ is the orthogonal projection onto the kernel of the Ricci contraction $`R_{ib} = \sum_a R^{\mathrm{curv}}_{aiab}`$, which is the orthogonal complement of the image of $`A \mapsto A \odot_{\mathrm{KN}} I`$. Therefore $`W(T_\sigma) = W(T)`$ identically. Taking $`w = h`$ and $`\sigma = -\frac{1}{m+2}`$ yields $`W(T) = W(T_\circ)`$ for the harmonic part $`T_\circ = T - \frac{3}{m+2}\mathrm{sym}_3(h \otimes I)`$.

*(Relation to Fox's conformal extension: for a unit harmonic Einstein cubic $`T_0`$ on $`\mathbb{R}^n`$ ($`n \ge 3`$), padding by a zero axis $`e_{n+1}`$ gives $`T_p = T_0 \oplus 0`$ on $`\mathbb{R}^{n+1}`$ with $`\frac{2}{n-1}\lVert \mathrm{Ric}_0(T_p)\rVert_F^2 + \frac{1}{n(n+1)}s(T_p)^2 = \frac{1}{n(n-1)}`$, so $`\lVert W(T_p)\rVert_F^2 = \lVert W(T_0)\rVert_F^2`$. Let $`H_e = \bigl(n(n + 3)\bigr)^{-1/2}\bigl[(n + 3)e_{n+1}^{\otimes 3} - 3\,\mathrm{sym}_3(e_{n+1} \otimes I)\bigr] \in S(\mathcal{H}^3(\mathbb{R}^{n+1}))`$ (entries $`n`$ at $`(n + 1, n + 1, n + 1)`$ and $`-1`$ at each permutation of $`(i, i, n + 1)`$ for $`i \le n`$, up to the normalizing factor). By Weyl shift invariance and associativity of the orthogonal 1D summand $`\mathbb{R} e_{n+1}`$, $`\frac{1}{2}\lVert W(\cos t\,T_p + \sin t\,H_e)\rVert_F^2 = \cos^4 t \cdot \frac{1}{2}\lVert W(T_0)\rVert_F^2`$, which decreases strictly on $`(0, \pi/2)`$ whenever $`W(T_0) \neq 0`$. Fox's exact Killing-Einstein conformal extension $`n \to n + 1`$ (`arXiv:2004.12343v2`, Lemma `confextensionlemma`) sits at an interior angle of this circle (`h = 0`, $`\mathrm{Ric}_0 = 0`$, so the tangential gradients of $`\lVert \mathrm{Ric}_0\rVert_F^2`$ and $`(\lVert h\rVert^2 - \lVert T\rVert_F^2)^2`$ both vanish there), hence is never critical for the harmonic Weyl energy or any $`\mathcal{L}_{\alpha,\gamma}`$ when $`W(T_0) \neq 0`$.)*

**2. Exact $`\alpha = 0`$ conformal lift.** In an orthonormal basis with unit vector $`w = e_1`$, $`\mathrm{sym}_3(e_1 \otimes I)`$ has entry $`1`$ at $`(1, 1, 1)`$ and $`1/3`$ at the $`3(m - 1)`$ permutations of $`(1, i, i)`$ ($`i \ge 2`$), so $`\lVert \mathrm{sym}_3(w \otimes I)\rVert_F^2 = 1 + \frac{m - 1}{3} = \frac{m + 2}{3}`$ and $`h(\mathrm{sym}_3(w \otimes I)) = \frac{m + 2}{3} w`$. Setting $`k := \frac{m + 2}{3}`$, $`u_0 := \frac{m - 1}{m + 2}`$, and the unit tensor $`W_w := k^{-1/2}\mathrm{sym}_3(w \otimes I)`$, every unit harmonic tensor $`T_0 \in S(\mathcal{H}^3(\mathbb{R}^m))`$ obeys $`\langle T_0, W_w\rangle = k^{-1/2}\langle h(T_0), w\rangle = 0`$. Parametrizing the unit sphere by $`T(u, w) = \sqrt{u}\,T_0 + \sqrt{1 - u}\,W_w`$ ($`u \in [0, 1]`$) gives $`\lVert h(T)\rVert^2 = k(1 - u)`$ and $`\lVert h(T)\rVert^2 - 1 = k(u_0 - u)`$. By Weyl shift invariance and degree-4 homogeneity, with $`W_0(T_0) := \frac{1}{2}\lVert W(T_0)\rVert_F^2`$,

```math
\mathcal{L}_{0,\gamma}\bigl(T(u, w)\bigr) = W_0(T_0)\,u^2 + \gamma k^2 (u - u_0)^2.
```

For any $`\gamma > 0`$ and $`W_0(T_0) > 0`$, this is a strictly convex quadratic in $u$ with unique minimum

```math
u_\star(\gamma) = \frac{\gamma k^2}{W_0 + \gamma k^2}\,u_0 \in (0, u_0), \qquad \lVert h_\star\rVert^2 = 1 + \frac{(k - 1)W_0}{W_0 + \gamma k^2} > 1,
```

independent of $`w \in S^{m-1}`$, and minimum value $`\frac{\gamma k^2 u_0^2 W_0(T_0)}{W_0(T_0) + \gamma k^2}`$, which is strictly increasing in $`W_0(T_0)`$.

**3. Exact $`\mathrm{Ric}_0`$ shift law and uniqueness of the $`(n - 1, 1)`$ spike.** Contracting $`l = a`$ in $`(A \odot_{\mathrm{KN}} I)_{liab}`$ gives $`(m - 2)A_{ib} + (\mathrm{tr}\,A)\delta_{ib}`$. Applying this to $`B_\sigma`$ above and taking the trace-free part yields, for every $`T \in \mathrm{Sym}^3(\mathbb{R}^m)`$,

```math
\mathrm{Ric}_0(T_\sigma) = \mathrm{Ric}_0(T) + (m - 2)\sigma\!\left(M_w - \tfrac{1}{m}\langle h, w\rangle I\right) + (m - 2)\sigma^2\!\left(w w^\top - \tfrac{1}{m}\lVert w\rVert^2 I\right).
```

Now take $`T = c T_0`$ where $`T_0 \in S(\mathcal{H}^3(\mathbb{R}^m))`$ is unit harmonic Einstein ($`h(T_0) = 0`$, $`G(T_0) = \frac{1}{m}I`$, so $`\mathrm{Ric}_0(T_0) = 0`$ and $`\mathrm{tr}(M_w) = 0`$) and assume $`\lVert w\rVert = 1`$. Then $`\mathrm{Ric}_0(T_\sigma) = (m - 2)\sigma\bigl[c M_w + \sigma(w w^\top - \frac{1}{m}I)\bigr]`$. Using $`\lVert M_w\rVert_F^2 = w^\top G(T_0) w = \frac{1}{m}`$, $`\lVert w w^\top - \frac{1}{m}I\rVert_F^2 = \frac{m - 1}{m}`$, and $`\langle M_w, w w^\top - \frac{1}{m}I\rangle = w^\top M_w w = T_0(w, w, w)`$,

```math
\lVert \mathrm{Ric}_0\bigl(c T_0 + 3\sigma\,\mathrm{sym}_3(w \otimes I)\bigr)\rVert_F^2 = (m - 2)^2\sigma^2\!\left(\frac{c^2}{m} + \sigma^2\frac{m - 1}{m} + 2c\sigma\,T_0(w, w, w)\right).
```

Finally, let $`T_0`$ be the unit-normalized trace-free cubic of a simple Euclidean Jordan algebra $`J = \mathbb{R} u \oplus J_0`$ of rank $`n \ge 3`$, so $`T_0(w, w, w) = \kappa_3\,\mathrm{tr}_J(w^3)`$ with $`\kappa_3 = \lVert T_\ast\rVert_F^{-1} > 0`$. Fixing $`c\sigma > 0`$ (the sign $`c\sigma < 0`$ gives the same tensor with $`-w`$), critical points of $`f(w) = \mathrm{tr}_J(w^3) - \frac{\mu}{2}(\mathrm{tr}_J(w^2) - 1) - \nu\,\mathrm{tr}_J(w)`$ satisfy $`3 w^2 - \mu w - \nu I = 0`$. By the Jordan spectral theorem, $w$ diagonalizes in a Jordan frame with at most two distinct eigenvalues: say $k$ copies of $`a = (n - k)/r`$ and $`n - k`$ copies of $`b = -k/r`$, where $`1 \le k \le n - 1`$ and $`r = \sqrt{n k (n - k)}`$. Then $`\mu = 3(a + b) = 3(n - 2k)/r`$ and $`\mathrm{tr}_J(w^3) = (n - 2k)/\sqrt{n k (n - k)}`$, whose derivative in $k$ is $`-n^{3/2}/(2(k(n - k))^{3/2}) < 0`$. Moreover, in the Peirce decomposition of $w$, the Hessian quadratic form $`D^2 f(w)[\delta w, \delta w] = 6\,\mathrm{tr}_J(w \circ (\delta w)^2) - \mu\,\mathrm{tr}_J((\delta w)^2)`$ vanishes on the off-diagonal $`\mathrm{Aut}(J)`$-orbit block (where $`w \circ \delta w = \frac{a + b}{2}\delta w = \frac{\mu}{6}\delta w`$), equals $`(6a - \mu) = +3n/r > 0`$ on the trace-free $a$-block $`J_{k,0}`$, and equals $`(6b - \mu) = -3n/r < 0`$ on the trace-free $b$-block $`J_{n-k,0}`$. Every intermediate split $`2 \le k \le n - 2`$ is therefore a saddle, whereas $`k = n - 1`$ (where $`J_{1,0} = \{0\}`$ vanishes, giving $`w_\star = \mathrm{diag}(1, \dots, 1, -(n - 1))/\sqrt{n(n - 1)}`$) is the **unique** local and global Morse-Bott minimizer of $`w \mapsto \lVert \mathrm{Ric}_0(T_\sigma)\rVert_F^2`$ on $`S(J_0)`$, with its only null directions tangent to the $`\mathrm{Aut}(J)`$-orbit (hence absorbed into the ambient $`O(m)`$-orbit of $`T_\sigma`$).
