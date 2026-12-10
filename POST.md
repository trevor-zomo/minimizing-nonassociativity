# Minimizing Non-Associativity: Why Only Quantum Algebras Froze (So Far)

*From a Lean 4 curvature identity through a falsified neural-network detour, a subtle software bug, and a three-line theorem about Euclidean Jordan algebras.*

> **How this started:** This came out of an exploratory, AI-assisted session combining Python experiments with Lean 4 around a basic question in representation: when we encode systems in continuous vector spaces, when does a coupled algebraic rule stop factoring back into independent scalar switches?
>
> Symmetric matrices (two-way interactions) always diagonalize into independent modes; three-way interactions don't. Reducing the question to a single polynomial on symmetric 3-tensors surfaced a sharp lower bound, formalized here in Lean 4, and a dimensional shift at dimension 45, where Euclidean Jordan algebras (the matrix algebras underlying quantum observables and Wishart statistics) lock into locally stable basins.
>
> *Scope:* Results below are separated into kernel-checked Lean 4 proofs, short analytic derivations, numerical sweeps, open conjectures, and negative tests (including a bilinear-MLP probe), with Fox (`arXiv:2211.01073`) noted as the closest prior work.

---

Pick a totally symmetric 3-tensor $`T \in \mathrm{Sym}^3(\mathbb{R}^m)`$ of unit Frobenius norm $`\lVert T\rVert_F = 1`$. That single object defines a commutative multiplication on $`\mathbb{R}^m`$ with an invariant inner product:

```math
(x \star y)_c = \sum_{a,b=1}^m T_{abc}\, x_a y_b, \qquad (M_a)_{bc} = T_{abc}.
```

Ask the simplest possible variational question: **what happens when you try to make this algebra associative by minimizing the squared commutator energy**

```math
\mathcal{L}(T) = \sum_{1 \le a < b \le m} \lVert [M_a, M_b]\rVert_F^2 = \mathrm{tr}(G^2) - \sum_{a,b,c,d,e,f} T_{abc} T_{ade} T_{bdf} T_{cef},
```

where $`G_{ab} = \mathrm{tr}(M_a M_b)`$ is the flattening Gram matrix and $`h_a = \mathrm{tr}(M_a)`$ is the trace vector?

The global zeros ($`\mathcal{L}(T) = 0`$) are completely classical: commuting symmetric matrices diagonalize simultaneously, so after an orthogonal rotation $T$ is **ODECO** (orthogonally decomposable). That is just diagonal multiplication $`e_i \star e_j = \lambda_i \delta_{ij} e_i`$, i.e., independent scalar switches with zero cross-talk.

Wait until the dimension reaches $m = 45$, though, and something unexpected locks in. The $`9 \times 9`$ real symmetric matrices $`\mathrm{Sym}(9, \mathbb{R})`$ under the Jordan anticommutator $`X \circ Y = \frac{1}{2}(XY + YX)`$ (one of the observable algebras classified by Jordan, von Neumann, and Wigner) freeze into a **strict Morse–Bott local minimum** at strictly positive curvature, surrounded by an energy barrier on every normal direction.

This post documents what happened when we stopped philosophizing about that observation and tried to falsify every piece of it. Several of our cleanest intuitions died on contact with code. What survived is much smaller, tighter, and cleaner than where we started.

---

## 1. One tensor, three dictionaries

The same curvature tensor $`R_{lijk} = ([M_j, M_k] e_i)_l`$ (which obeys the algebraic Bianchi and pair symmetries identically because $T$ is totally symmetric) wears different names across math and statistics:

- **Tensor optimization:** $`\mathcal{L}(T) = 0`$ defines the ODECO variety behind orthogonal symmetric tensor decomposition, latent-variable methods, and ICA. Spurious local minima of $`\mathcal{L}(T)`$ directly refute global benignness of the natural basis-free commutativity objective.
- **Nonassociative algebra:** Daniel J. F. Fox studies this exact curvature tensor in *Sectional nonassociativity of metrized algebras* (`arXiv:2211.01073`, *Ann. Mat. Pura Appl.* 203, 2024), connecting nonnegative sectional nonassociativity to the Norton inequality in Majorana/Griess algebras. At a single point, $`[M_a, M_b] = 0`$ is also the WDVV associativity equation.
- **Information geometry:** For *any* regular exponential family with log-partition function $`\psi(\theta)`$, Fisher metric $`g_{ij} = \partial_i \partial_j \psi`$, and Amari–Chentsov skewness tensor $`C_{ijk} = \partial_i \partial_j \partial_k \psi`$, the fourth derivatives of $`\psi`$ cancel identically in the Fisher–Rao Riemann tensor: $`R^{\text{Fisher}}_{lijk} = -\frac{1}{4}([M_j, M_k]e_i)_l`$. Normalized to $`\lVert C\rVert_g = 1`$:
  - $`\mathcal{L}(C) = 8\,\lVert R^{\text{Fisher}}\rVert_F^2`$ (the Fisher–Rao Kretschmann scalar),
  - $`S^{\text{Fisher}} = \frac{1}{4}(1 - \lVert h\rVert^2)`$ (harmonic tensors $h = 0$ sit at maximal positive scalar curvature; $`\lVert h\rVert^2 = 1`$ is scalar-flat; $`\lVert h\rVert^2 > 1`$ is negative curvature),
  - **ODECO** = locally Euclidean (independent 1D) exponential families,
  - **regular $m$-simplex** ($`h = 0`$) = the uniform categorical/multinomial distribution (round sphere $S^m$),
  - **$`\mathrm{Sym}(n, \mathbb{R}), \mathrm{Herm}(n, \mathbb{C}), \mathrm{Herm}(n, \mathbb{H})`$** = real, complex, and quaternionic Wishart covariance families.

Just like in Riemannian geometry, the quartic energy $`\mathcal{L}(T)`$ splits orthogonally into Weyl, traceless-Ricci, and scalar parts ($`m \ge 3`$):

```math
\mathcal{L}(T) = \tfrac{1}{2}\lVert W\rVert_F^2 + \frac{2}{m-2}\lVert \mathrm{Ric}_0\rVert_F^2 + \frac{1}{m(m-1)}\bigl(\lVert h\rVert^2 - \lVert T\rVert_F^2\bigr)^2.
```

We formalized this identity and five consequences in Lean 4 (`v4.36.0` + Mathlib) under [`lean/Statement.lean`](lean/Statement.lean), all verified by `lake env lean Audit.lean` with zero `sorry` and strictly the standard axioms `[propext, Classical.choice, Quot.sound]`:

1. `main_weyl_ricci_scalar`: the exact three-term decomposition above for every $`m \ge 3`$.
2. `main_dim_two_identity_and_bounds`: for $m = 2$, $`\mathcal{L}(T) = \frac{1}{2}(\lVert T\rVert_F^2 - \lVert h\rVert^2)^2`$, bounded by $`\frac{1}{2}`$ overall and $`\frac{1}{18}`$ when $`\lVert h\rVert^2 \ge \lVert T\rVert_F^2`$ (where the univariate Gaussian $`\mathcal{N}(\mu, \sigma^2)`$ sits at $`\lVert h\rVert^2 / \lVert T\rVert_F^2 = 9/7`$).
3. `main_harmonic_bounds`: whenever $T$ is harmonic ($`h = 0`$, $`m \ge 2`$), $`\mathcal{L}(T) \ge \frac{1}{m-1}\lVert G\rVert_F^2 \ge \frac{1}{m(m-1)}\lVert T\rVert_F^4`$.
4. `main_simplex_attainment`: the centered regular $m$-simplex cubic hits exact equality.
5. `main_harmonic_rigidity`: **only** positive scalar multiples of centered regular $m$-simplex cubics attain the harmonic floor (every equality case lifts to a flat ODECO tensor on $`\mathbb{R}^{m+1}`$).
6. `main_lorentzian_twin`: for every $`m \ge 2`$, $`2x_0^3 + 3x_0 \sum_{i \ge 1} x_i^2`$ has opposite-sign constant curvature ($`\lVert h\rVert^2 > \lVert T\rVert_F^2`$) and hits the scalar-gap bound with $`W = \mathrm{Ric}_0 = 0`$.

*(Caveat: we have not yet audited Fox `arXiv:2211.01073` line-by-line, so treat `lean/` as a machine-checked foundation rather than a formal novelty claim on the curvature splitting itself.)*

---

## 2. A tempting detour that failed: bilinear MLPs

Because a gated bilinear MLP $`f(x) = D((Wx) \odot (Vx))`$ is literally a 3-tensor, our first applied bet was straight out of mechanistic interpretability: train tiny bilinear MLPs with `AdamW` on sparse superposition and group multiplication ($`\mathbb{Z}_{17}`$, $`S_4`$), drop their learned 3-tensors into the curvature probe (together with a normalized Jordan defect $`\mathcal{J}(T)`$ measuring $`\lVert [M_x, M_{x \star x}]\rVert_F / \lVert M_x M_{x \star x}\rVert_F`$ over random Gaussian $x$), and see if networks settle onto either the Weyl-flat regular simplex or a Jordan algebra.

The probe worked blindly. Trained unconstrained from scratch on random orthogonal rotations $`Q \in O(m)`$, it recovered ODECO, `Sym(3)`, `Sym(4)`, regular simplices, and `SU(3)` $`d_{abc}`$ to `rel_mse = 0.000` (`J_def = 0.000` on `Sym(3, 4)`). The hypothesis itself **failed cleanly** ([`bilinear_mlp/`](bilinear_mlp/)):

![Bilinear MLP falsification: ReLU superposition jump at N = m + 1 and untied group grokking staying far from Jordan](figures/04_bilinear_mlp_falsification.png)

- **Group multiplication never becomes Jordan, even after grokking to 100% test accuracy.** Untied cross-slot runs on $`\mathbb{Z}_{17}`$ ($`m = 18`$) and $`S_4`$ ($`m = 24`$) hit `te = 1.00`, while `J_def` rose *above* the Gaussian null (`1.38 → 7.32 → 3.07` for $`\mathbb{Z}_{17}`$; `1.31 → 2.65` for $`S_4`$). Tying input and output embeddings into one metric space ($`U = E^\top`$) did snap $`\lVert h\rVert^2`$ onto the scalar-flat surface (`1.02–1.26`) and reduced rank-adjusted curvature `L · r_G` by `10.8×` on $`\mathbb{Z}_{17}`$ and `4.2×` on $`S_4`$, yet curvature remained ~90% Weyl with `J_def = 1.41–2.91`. Whitening the embedding covariance didn't rescue it either. Cross-entropy constrains discrete group-element margins, not polynomial identities across all of $`\mathbb{R}^m`$.
- **Sparse ReLU superposition ignores the regular simplex.** Linear readouts at $m = 6$ hit the Eckart–Young rank ceiling $(N - m)/N$ (`0.143, 0.250, 0.500`). Adding a ReLU readout shattered that ceiling right at $N = m + 1 = 7$ (`mse = 0.012`), not by settling onto the symmetric regular 6-simplex (`L/null = 0.254`), but via an abrupt **symmetry-breaking phase flip** out of ODECO (`sym: 0.975 → 0.559`, `L/null: 0.104 → 1.679`). Forcing $T$ to remain totally symmetric stalled at `mse = 0.187` at $N = 7$, showing that unconstrained training exploits non-symmetric cancellation between inputs and output.

That ReLU flip at $N = m + 1$ is a neat small curiosity in its own right, but it has nothing to do with Jordan algebras. We dropped the ML pitch and went back to the underlying variational landscape.

---

## 3. Exact undeformed Jordan algebras freeze above $`n_\star(\beta) = 4 + 4/\beta`$

Originally, only *trace-deformed* `Sym(n, ℝ)` (with slightly shifted trace couplings and nonzero `J_def`) was critical for standard $`\mathcal{L}(T)`$, which felt faintly accidental. Solving for the exact weights $`(\alpha_\star, \gamma_\star)`$ in the two-parameter family

```math
\mathcal{L}_{\alpha,\gamma}(T) = \tfrac{1}{2}\lVert W\rVert_F^2 + \alpha\,\lVert \mathrm{Ric}_0\rVert_F^2 + \gamma\,\bigl(\lVert h\rVert^2 - \lVert T\rVert_F^2\bigr)^2
```

that annihilate the Riemannian gradient on **literal, undeformed** Euclidean Jordan algebras (`J_def = 0`) produced a surprise: $`\alpha_\star = \alpha_{\mathrm{std}} = \frac{2}{m-2}`$ and $`\gamma_\star = \frac{3}{2}\gamma_{\mathrm{std}} = \frac{3}{2m(m-1)}`$, independent of both rank $n$ and Dyson index $`\beta \in \{1, 2, 4, 8\}`$:

```math
\mathcal{L}_\star(T) = \sum_{a<b}\lVert [M_a, M_b]\rVert_F^2 + \frac{1}{2m(m-1)}\bigl(\lVert h\rVert^2 - \lVert T\rVert_F^2\bigr)^2
```

(on a unit-skewness exponential family, $`\frac{1}{8}\mathcal{L}_\star(C) = \lVert R^{\text{Fisher}}\rVert_F^2 + \frac{1}{m(m-1)}(S^{\text{Fisher}})^2`$).

Even better, the reason turned out to be a **three-line calculation** (written out in full in [Appendix A](#appendix-a-universal-undeformed-criticality)). Because $`[M_a, M_b]`$ is an inner derivation on every Jordan algebra, $`\nabla \mathcal{L}(T) = 2\,\mathrm{sym}_3(R \cdot T)`$. On every *simple* Euclidean Jordan algebra of dimension $`m = n + \frac{\beta}{2}n(n-1)`$, $`R = \frac{\beta n}{4}(I - u \otimes u)`$ vanishes along the normalized unit $`u = e/\sqrt{n}`$ and is scalar on $`e^\perp`$, so the single non-radial gradient piece cancels identically against $`\nabla[(\lVert h\rVert^2 - \lVert T\rVert_F^2)^2]`$ at $`c_s = \frac{1}{2m(m-1)}`$. For rank $`n \ge 3`$, $`(\alpha_\star, \gamma_\star)`$ is unique.

A second short calculation ([Appendix B](#appendix-b-parameter-invariance-of-the-highest-weight-mode)) evaluates the Riemannian Hessian on the highest-weight trace-free mode $`V = \frac{1}{\sqrt{2}}(z^{\otimes 3} + \bar z^{\otimes 3})`$ (where $`z = \frac{1}{2}(p_1 - p_2 + i\sqrt{2}f)`$ satisfies $`z \circ z = 0`$): all first variations $dh, dG, dB, dR, ds$ vanish, and eliminating the sphere Lagrange multiplier via the traceless-amplitude stationarity equation cancels **all four** parameters $`(a, b, \alpha, \gamma)`$ identically:

```math
\lambda_{[6]}(T) = \frac{\beta c^2}{2}\!\left(n - 4 - \frac{4}{\beta}\right).
```

That single line forces instability whenever $`n < n_\star(\beta) = 4 + 4/\beta`$ and marginality at $`n = n_\star(\beta)`$ across the entire $`(\alpha, \gamma)`$ plane and every trace deformation $(a, b)$, including fixed-$`\lVert h\rVert^2`$ and fixed-$`\mathrm{Ric}_0`$ slices. Plugging $`n_\star(\beta)`$ into $`m = n + \frac{\beta}{2}n(n-1)`$ gives the critical dimension

```math
m_\star(\beta) = 6\beta + 18 + \frac{12}{\beta},
```

which hits $m = 36$ simultaneously for real `Sym(8, ℝ)` and complex `Herm(6, ℂ)`, hits $m = 45$ for quaternionic `Herm(5, ℍ)`, and leaves both the exceptional Albert algebra $`J_3(\mathbb{O})`$ ($`n = 3 < 4.5`$, $m = 27$) and all spin factors ($`n = 2`$) unstable. (As a neat visual check, at $n = 4$ all three classical lines cross at the exact same value $`\lambda_{[6]} = -2`$, independent of $`\beta`$.)

![Exact stability threshold across all five JNW families under L_* and Matsuo M_eta(S_10) barrier](figures/01_jnw_stability.png)

Using a matrix-free Hessian that applies the $`K_4`$ symmetry identity $`\mathrm{sym}_3(D^2(-I_2)(T)[V]) = -12\,\mathrm{sym}_3(P^\top V_{(2)})`$ and projects out the $`\mathfrak{so}(m)`$ orbit via its $`n_{\mathrm{rot}} \times n_{\mathrm{rot}}`$ Gram matrix ([`algebra_phases/core.py`](algebra_phases/core.py)), we checked the full ambient normal spectrum on **21 undeformed JNW algebras** across all five families ([`algebra_phases/verify_jordan.py`](algebra_phases/verify_jordan.py)). Every case satisfied $`|g_R| \in [1.1\times 10^{-17}, 2.4\times 10^{-16}]`$ and matched $`\lambda_{\min}\lVert T_J\rVert_F^2 = \frac{\beta}{2}(n - 4 - 4/\beta)`$ to `≤ 9.5e-14`:

| Family | $`\beta`$ | `n` tested | `m` | Marginal (`λ_min = 0`) | Verified strict local minima (`λ_min · ‖T_J‖²`) |
|---|---:|---|---|---|---|
| `Spin(d)` | `2, 4, 8` | `2` | `4, 6, 10` | none | none (`-4.0, -6.0, -10.0`) |
| `Sym(n, ℝ)` | `1` | `3..10` | `6..55` | `Sym(8, ℝ)` (`m = 36`, `aut = 28`) | `Sym(9)` (`+0.5`, `m = 45`), `Sym(10)` (`+1.0`, `m = 55`) |
| `Herm(n, ℂ)` | `2` | `3..7` | `9..49` | `Herm(6, ℂ)` (`m = 36`, `aut = 35`) | `Herm(7)` (`+1.0`, `m = 49`) |
| `Herm(n, ℍ)` | `4` | `3..6` | `15..66` | `Herm(5, ℍ)` (`m = 45`, `aut = 55`) | `Herm(6)` (`+2.0`, `m = 66`) |
| `J₃(𝕆)` | `8` | `3` | `27` | none | none (`-6.0`, `aut = 52 = dim F₄`) |

*Honest proof gap:* instability for $`n < n_\star(\beta)`$ and marginality at $`n_\star(\beta)`$ are proved for all $`n, \beta`$. Strict positivity of the *other* `Aut(J)` isotypic Hessian blocks for $`n > n_\star(\beta)`$ is so far verified numerically on the full ambient Hessian through `Sym(10, ℝ)`, `Herm(7, ℂ)`, and `Herm(6, ℍ)`, rather than proved symbolically for all $n$.

---

## 4. Searching for non-Jordan minima (and getting ambushed at `n = 15`)

Once Jordan algebras freeze at $`m \ge 45`$, the natural question is whether they are special, or merely the first entry in a crowded zoo of stable axial, Ising, Griess, and combinatorial algebras:

- **Matsuo / Ising algebras $`M_\eta(S_n)`$** (Panel B above, [`algebra_phases/probe_candidates.py`](algebra_phases/probe_candidates.py)): At $n = 10$ ($`m = 45`$), $`\mathcal{L}(\eta)`$ rises from `0` (ODECO, $`\eta = 0`$) smoothly past the Ising fusion value ($`\eta = 1/4`$) over a barrier near $`\eta \approx 0.35`$, then drops straight into exact `Sym(9, ℝ)` ($`\eta = 1/2`$). Optimizing over the *entire* 8-dimensional $`S_n`$-invariant slice of $`\mathrm{Sym}^3(\mathbb{R}^{\binom{n}{2}})`$ (by Palais's Principle of Symmetric Criticality), extra discrete `aut = 0` saddles show up only at $n = 6, 7$. For $n = 8, 9, 10, 11$, every nonzero critical point we found enhanced symmetry spontaneously from discrete $`S_n`$ to continuous $O(n-1)$ deformed `Sym(n-1, ℝ)`.
- **Unitalized Norton (Griess-type) algebras $`\mathbb{R}\cdot 1 \oplus V`$ and direct sums:** `Hamming H(2, 4..8)` ($`m = 10..50`$, `λ_min / L ≈ −7.25` to `−8.09`), `Petersen V₅` (`−11.68`), `Clebsch V₁₀` (`−11.21`), `Paley P(13, 17, 29)`, and `Hoffman–Singleton V₂₁, V₂₈` all stayed strongly unstable saddles (`Schläfli V₆` has a vanishing Norton product; `Paley P(37..61)`, `Schläfli V₂₀`, `Sp(6,2)`, and `STS(9)` are not ambiently critical in the 1-cubic ansatz). Direct sums $`k\,\mathrm{Sym}(n)`$ simply divide `λ_min` by $k$, never stabilizing sub-threshold blocks.
- **The dramatic near-miss (`Triang T(n) = ℝ·1 ⊕ [n−2, 2]`):** Hollow zero-row-sum symmetric $`n \times n`$ matrices (discrete symmetry `aut = 0`, non-Jordan `J_def ≈ 0.21–0.24`, dimension $`m = \frac{(n-1)(n-2)}{2} = \dim \mathrm{Sym}(n-2)`$). Blending compressed matrix multiplication $`\mathrm{tr}(X^3)`$ with a small negative entrywise cube $`\sum X_{ij}^3`$ (`sch/mat` shrinking smoothly from `-0.2313` at $n = 7$ to `-0.0155` at $n = 17$) gave an ambient critical branch whose smallest eigenvalue raced straight toward zero: `-9.08 L` ($`n=7`$), `-6.06 L` ($`8`$), `-4.36 L` ($`9`$), `-3.27 L` ($`10`$), `-2.48 L` ($`11`$), `-1.85 L` ($`12`$), `-1.15 L` ($`13`$), `-0.60 L` ($`14`$). A straight-line extrapolation pointed directly at a discrete, non-Jordan local minimum by $n = 15$ ($`m = 91`$).

Pushing the matrix-free Hessian out to $n = 17$ ($`m = 120`$, ambient dimension $`D = 295{,}240`$, [`algebra_phases/probe_triang.py`](algebra_phases/probe_triang.py)) exposed a twist:

![Triang T(n) ambient eigenvalue trajectory from n=7 to n=17 and zoomed mode crossing at n=14..17](figures/02_triang_mode_crossing.png)

The dominant trace-free (`dh_V = 0`) mode really *did* march straight past zero between $n = 15$ (`-0.1678 L`) and $n = 16$. Right before it crossed, however, **two** quieter negative clusters remained underneath (verified to residual `≤ 1.6e-13` at $n = 14, 15, 16$, and `tol = 5e-6` at $n = 17$):

1. A trace-coupled mode (`dh_V ≈ 0.003–0.009`) flattening at `-0.2422 L` ($`n=14`$) → `-0.2283 L` ($`15`$) → `-0.2188 L` ($`16`$) → `-0.2114 L` ($`17`$).
2. A tiny secondary cluster scaling closely like $`-3.5\,\mathcal{L}/n^2`$: `-0.0203 L` ($`14`$) → `-0.0164 L` ($`15`$) → `-0.0139 L` ($`16`$) → `-0.0122 L` ($`17`$).

Perturbing `±0.02` along the lowest two unstable eigenvectors and running L-BFGS-B sent **20 / 20** runs across $T(11..15)$, including all `4 / 4` runs off $T(15)$'s newly dominant `-0.2283 L` mode, straight back to ODECO ($`\mathcal{L} = 0`$, $`h^2 \approx 1.000`$, `J_def = 0.000`). So through $`D = 295{,}240`$, no non-Jordan, non-classical local minimum has materialized.

---

## 5. A backwards guess, a bug catch, and the `α` phase boundary

Can you deform $`(\alpha, \gamma)`$ to eliminate the `Sym(9, ℝ)` trap while keeping $`\mathcal{L}_{\alpha,\gamma} > 0`$ off ODECO?

- **Wrong guess:** Because `Sym(9, ℝ)` sits at $`\lVert h\rVert^2 = 1.786`$ (and `2.151` once deformed under $`\mathcal{L}`$) while spending only `3.6%` of its energy in the scalar term, we guessed that cranking up $`\gamma`$ to pin $`\lVert h\rVert^2 = 1`$ would crush the trap. It did the opposite: at $`\gamma = 1.0`$, `Sym(9, ℝ)` grew *slightly more* stable (`λ_min: +3.864e-3 → +4.185e-3`), and Appendix B shows why: $`\lambda_{[6]}`$ does not even see $`\gamma`$.
- **Software bug masquerading as physics:** Sweeping the traceless-Ricci weight $`\alpha`$ downward initially made `Sym(8, 9)` vanish abruptly between `0.50×` and `0.80× α_std`. Cross-checking against the exact closed-form reduced polynomial on $(a, b, c)$ exposed a bug in the exploratory helper `coeff_rs`: leaving `gamma=None` zeroed the *offset* `c_s = 0` instead of holding `gamma = γ_std` fixed, silently shifting the effective scalar weight to $`\gamma_{\mathrm{eff}} = \gamma_{\mathrm{std}} + (\alpha - \alpha_{\mathrm{std}})/m`$, which hits zero right at `0.511364× α_std` on `Sym(9)`. (Fixed and regression-tested in [`algebra_phases/core.py`](algebra_phases/core.py).)

Holding $`\gamma = g_m / (m(m-1))`$ genuinely fixed ([`algebra_phases/alpha_bifurcation.py`](algebra_phases/alpha_bifurcation.py)) gave a much cleaner result:

![Universal large-n alpha fold curve, Sym(9) ambient eigenvalue drop preceding the fold, and capture radius](figures/03_alpha_phase_diagram.png)

**1. Universal large-$`n`$ fold (Panel A).** Across all three fields $`\mathbb{R}, \mathbb{C}, \mathbb{H}`$ (checked at $n = 2000$ to within `≤ 5e-4`), the trace-deformed Jordan branch hits a saddle-node along the single curve

```math
\frac{\alpha_c}{\alpha_{\mathrm{std}}} \to \frac{g_m}{2g_m + 3}, \qquad h_c^2 \to 1 + \frac{3}{2g_m}
```

(`1/5` at $`\gamma_{\mathrm{std}}`$, `1/4` at $`\gamma_\star`$, approaching `1/2` as $`g_m \to \infty`$).

**2. Ambient instability strikes even earlier (Panel B).** On `Sym(9, ℝ)` ($`m = 45`$), $`\lambda_{[6]}`$ stays flat and positive right up to the `0.1765×` fold, yet a *different* normal mode plunges negative just beforehand (`+3.818e-3` at `0.25×` → `-1.239e-2` at `0.18×`). At fixed $`\gamma = 1.0`$ ($`h^2 \approx 1`$), the fold disappears (the branch shrinks smoothly toward $`c \to 0`$ as $`\alpha \to 0`$), yet the same kind of ambient instability still turns `Sym(9, ℝ)` into a saddle between `0.50×` (`+4.128e-3`) and `0.25×` (`-2.392e-2`).

**3. Real basin, vanishing fractional volume (Panel C).** Perturbing exact `Sym(9, ℝ)` ($`D = 16{,}215`$) by a random orthogonal angle $`\theta`$ traps `4/4` L-BFGS runs out to $`\theta = 0.20\text{ rad}`$ (`~11.5°`) and `0/4` at $`\theta = 0.30\text{ rad}`$ under both $`\mathcal{L}_{\mathrm{std}}`$ and $`\mathcal{L}_\star`$. Dropping $`\alpha`$ to `0.15× α_std` (still strictly positive-definite on $`(W, \mathrm{Ric}_0, S)`$) traps `0/4` runs even at $`\theta = 0.05\text{ rad}`$ (`~2.9°`). Yet from generic initializations, the basin is astronomically narrow in volume: across **98 / 98** random and trace-biased starts ($`m = 8..64`$, up to $`D = 45{,}760`$; `data/random_basins.json` plus `check_bif_and_basins.py`), L-BFGS converged straight to ODECO without hitting a single Jordan or amorphous trap.

---

## 6. Two open conjectures (and clear limits)

What actually earns attention here is pure math and optimization theory, not a derivation of quantum mechanics and not a practical speedup for L-BFGS (since random starts already miss `Sym(9)` cleanly):

1. **Conjecture 1 (Variational JNW rigidity):** For $`\mathcal{L}(T)`$ (and $`\mathcal{L}_\star(T)`$) on $`S(\mathrm{Sym}^3(\mathbb{R}^m))`$, are ODECO tensors and (trace-deformed / undeformed) simple Euclidean Jordan algebras with $`n > 4 + 4/\beta`$ the *only* stable local minima? *(Wait-and-see: finite sweeps cannot rule out tiny-volume exotic islands, and `Triang T(n)`'s persistence at `−0.21 L` for large $`n`$ is still empirical.)*
2. **Conjecture 2 (Low-$`\alpha`$ ODECO benignness):** For $`0 < \alpha < \frac{1}{5}\alpha_{\mathrm{std}}`$ and $`\gamma = \gamma_{\mathrm{std}}`$ (or $`\alpha`$ safely below the ambient non-`[6]` instability), does $`\mathcal{L}_{\alpha,\gamma}`$ become globally free of spurious local minima on $`S(\mathrm{Sym}^3(\mathbb{R}^m))`$ in every dimension $m$?

If anything from the *process* stood out as much as the theorems, it was how often unverified intuition missed the mark: predicting Jordan MLPs, predicting the wrong sign on $`\gamma`$, extrapolating `Triang T(n)` straight across zero past a hidden orthogonal mode, and momentarily treating a `0.5×` cutoff caused by `gamma=None` as a phase boundary. Every real insight arrived only when a fast script or an exact cancellation refused to agree with the story.

---

## Appendix A: Universal undeformed criticality

Let $`(J, \circ, \langle\cdot,\cdot\rangle)`$ be a simple Euclidean Jordan algebra of rank $`n \ge 2`$, Peirce dimension $`\beta`$, and dimension $`m = n + \frac{\beta}{2}n(n-1)`$, endowed with the canonical trace inner product $`\langle X, Y \rangle = \mathrm{tr}(X \circ Y)`$ in which primitive idempotents have unit norm and the identity element $e$ satisfies $`\lVert e\rVert^2 = n`$. Set $`u = e/\sqrt{n}`$ and split $`J = \mathbb{R} u \oplus J_0`$.

**1. Gram, trace, and Ricci operators.** Since $`M_e = I`$, we have $`M_u = \frac{1}{\sqrt{n}}I`$, trace vector $`h = \frac{m}{\sqrt{n}}u`$, and $`B = M_h = \frac{m}{n}I`$. For a primitive idempotent $`p_1 = \frac{1}{n}e + x_1`$ ($`x_1 \in J_0`$, $`\lVert x_1\rVert^2 = \frac{n-1}{n}`$), the Peirce eigenvalues of $`M_{p_1}`$ are $1$ (mult. $1$) and $`\frac{1}{2}`$ (mult. $`\beta(n-1)`$), so $`\mathrm{tr}(M_{p_1}^2) = 1 + \frac{\beta}{4}(n-1)`$. Using $`\mathrm{tr}(M_e^2) = m = n\bigl(1 + \frac{\beta}{2}(n-1)\bigr)`$ and $`\mathrm{Aut}(J)`$-irreducibility of $`J_0`$ (for $`n \ge 3`$; direct check for $n = 2$), we obtain $`G = \frac{m}{n} u\otimes u + \lambda_G(I - u\otimes u)`$ with $`\lambda_G = 1 + \frac{\beta(n-2)}{4}`$. Hence $R := B - G$ is

```math
R = \rho\,(I - u\otimes u), \qquad \rho = \frac{m}{n} - \lambda_G = \frac{\beta n}{4},
```

and the scalar invariant is $`s := \lVert h\rVert^2 - \lVert T\rVert_F^2 = \mathrm{tr}(R) = (m - 1)\rho`$.

**2. Gradient of $`\mathcal{L}(T) = \frac{1}{2}\sum_{a,b}\lVert [M_a, M_b]\rVert_F^2`$.** Differentiating along $`V \in \mathrm{Sym}^3(J)`$ and using skew-symmetry of $`[M_a, M_b]`$ gives

```math
\langle \nabla\mathcal{L}(T), V \rangle = 2\sum_{a,b} \langle [M_a, M_b], [M_a, V_b] \rangle = -2\sum_{a,b} \langle [[M_a, M_b], M_a], V_b \rangle.
```

Because $J$ is a Jordan algebra, every $`D_{a,b} = [M_a, M_b]`$ is a derivation of $J$, so $`[[M_a, M_b], M_a] = M_{[M_a, M_b]a}`$. For any $`b, c \in J`$,

```math
\sum_a \langle c, [M_a, M_b]a \rangle = \sum_a \bigl(\langle M_a c, M_a b\rangle - \langle b\circ c, a^2\rangle\bigr) = G(b, c) - B(b, c) = -R(b, c),
```

so $`-\sum_a [[M_a, M_b], M_a] = M_{Rb}`$, giving $`\nabla\mathcal{L}(T) = 2\,\mathrm{sym}_3(R \cdot T)`$. *(Taking $`V = T`$ yields $`\mathcal{L}(T) = \frac{1}{2}\mathrm{tr}(RG) = \frac{1}{2}(m-1)\rho\lambda_G`$.)*

**3. Cancellation at $`c_s = \frac{1}{2m(m-1)}`$.** Substituting $`R = \rho(I - u\otimes u)`$, $`M_u = \frac{1}{\sqrt{n}}I`$, and $`\frac{1}{\sqrt{n}}u = \frac{1}{m}h`$,

```math
\nabla\mathcal{L}(T) = 2\rho\,T - \frac{2\rho}{m}\,\mathrm{sym}_3(h \otimes I).
```

Meanwhile, $`\nabla\bigl[c_s(\lVert h\rVert^2 - \lVert T\rVert_F^2)^2\bigr] = 4 c_s s\,\bigl(\mathrm{sym}_3(h \otimes I) - T\bigr) = 4 c_s (m-1)\rho\,\bigl(\mathrm{sym}_3(h \otimes I) - T\bigr)`$. Adding them kills $`\mathrm{sym}_3(h \otimes I)`$ identically when

```math
4 c_s (m - 1) = \frac{2}{m} \iff c_s = \frac{1}{2m(m-1)},
```

i.e., $`\gamma_\star = \gamma_{\mathrm{std}} + c_s = \frac{3}{2m(m-1)}`$ at $`\alpha_\star = \alpha_{\mathrm{std}} = \frac{2}{m-2}`$. The remaining gradient is purely radial, $`\nabla\mathcal{L}_\star(T) = \frac{2(m-1)\rho}{m} T`$, so by Euler's identity $`\mathcal{L}_\star(\hat{T}_J) = \frac{(m-1)\rho}{2m\lVert T_J\rVert_F^2} = \frac{\beta n(m-1)}{8m\lVert T_J\rVert_F^2}`$. For $`n \ge 3`$, adding $`c_r \lVert R\rVert_F^2`$ introduces a $`-2 c_r \rho \frac{m}{\sqrt{n}} u^{\otimes 3}`$ term linearly independent of $T$ and $`\mathrm{sym}_3(h\otimes I)`$, making $`(\alpha_\star, \gamma_\star)`$ unique.

---

## Appendix B: Parameter invariance of the highest-weight mode

Keep $`J = \mathbb{R} u \oplus J_0`$, write $`x \circ y = \frac{1}{\sqrt{n}}\langle x,y\rangle u + x * y`$ for $`x, y \in J_0`$ (with cubic tensor $`T_\ast`$ and $`\sum_{i \in J_0} L_{e_i}^2 = \kappa I_{J_0}`$, $`\kappa = \lambda_G - \frac{2}{n}`$), and consider any trace-deformed tensor $T(a, b, c)$ with $`u \star u = bu`$, $`u \star x = ax`$, $`x \star y = a\langle x,y\rangle u + c(x * y)`$, $`c \neq 0`$, normalized or critical under $`\mathcal{L}_{\alpha,\gamma} - \frac{\lambda_{\mathrm{rad}}}{4}\lVert T\rVert_F^2`$.

**1. Lagrange multiplier from the $c$-equation.** In $`\mathcal{L}_{\alpha,\gamma}(a,b,c) = I_1 - I_2 + c_r\lVert R\rVert_F^2 + c_s s^2`$, the quantities $`G_{uu}`$, $B$, and $`\lVert h\rVert^2`$ do not depend on $c$, while $`G_{J_0} = 2a^2 + c^2\kappa`$, $`R_{J_0} = B_{J_0} - G_{J_0}`$, $`\lVert T_\ast\rVert_F^2 = (m-1)\kappa`$, and the $c$-dependent part of $`I_2`$ is $`6 a^2 c^2 \lVert T_\ast\rVert_F^2 + c^4 I_2(T_\ast)`$. Setting $`\frac{\partial}{\partial(c^2)}\bigl(\mathcal{L}_{\alpha,\gamma} - \frac{\lambda_{\mathrm{rad}}}{4}\lVert T\rVert_F^2\bigr) = 0`$ and dividing by $`\lVert T_\ast\rVert_F^2`$ yields

```math
\lambda_{\mathrm{rad}} = 4 G_{J_0} - 12 a^2 - 4 c^2 \frac{I_2(T_\ast)}{\lVert T_\ast\rVert_F^2} - 4 c_r R_{J_0} - 4 c_s s.
```

Evaluating at undeformed Jordan ($`a = b = \frac{1}{\sqrt{n}}`$, $c = 1$, $`c_r = 0`$, $`c_s = \frac{1}{2m(m-1)}`$, $`\lambda_{\mathrm{rad}} = \frac{2(m-1)\rho}{m}`$) fixes the single $`T_\ast`$ constant:

```math
4\frac{I_2(T_\ast)}{\lVert T_\ast\rVert_F^2} = 4\lambda_G - \frac{12}{n} - 2\rho = 4 + \beta(n - 2) - \frac{12}{n} - \frac{\beta n}{2}.
```

**2. Rayleigh quotient on the highest-weight mode.** Pick two orthogonal primitive idempotents $`p_1, p_2 \in J`$ and a unit vector $`f \in J_{12}`$ (so $`f \circ f = \frac{1}{2}(p_1 + p_2)`$), and set $`z = \frac{1}{2}(p_1 - p_2 + i\sqrt{2}\,f) \in J_0^{\mathbb{C}}`$. Then $`\langle z, z\rangle = 0`$, $`\langle z, \bar z\rangle = 1`$, $`z \circ z = 0`$ (hence $`z \star z = 0`$ for all $a,b,c$), and $`z \circ \bar z = \frac{1}{2}(p_1 + p_2)`$, whose trace-free projection satisfies $`\lVert z * \bar z\rVert^2 = \frac{1}{2} - \frac{1}{n} = \frac{n-2}{2n}`$. Let $`V = \frac{1}{\sqrt{2}}(z^{\otimes 3} + \bar z^{\otimes 3}) \in \mathrm{Sym}^3(J_0)`$ ($`\lVert V\rVert_F = 1`$). Because $V$ sits in $`J_0`$ with $`\langle z, z\rangle = 0`$ and $`z \star z = 0`$, we have $`T_{(1)} V_{(1)}^\top = 0`$ (so $V$ is orthogonal to the $`\mathfrak{so}(m)`$ orbit and $dG = 0$), $`V \perp T`$, $dh = 0$, $dB = 0$, $dR = 0$, and $ds = 0$. Therefore:

- $`D^2 I_1[V,V] = 4 G_{J_0}`$,
- $`D^2 I_2[V,V] = 12\lVert z \star \bar z\rVert^2 = 12\bigl(a^2 + c^2\lVert z * \bar z\rVert^2\bigr) = 12 a^2 + 6 c^2 \frac{n-2}{n}`$,
- $`D^2(c_r\lVert R\rVert_F^2)[V,V] = -4 c_r R_{J_0}`$ and $`D^2(c_s s^2)[V,V] = -4 c_s s`$.

Subtracting $`\lambda_{\mathrm{rad}}`$, the terms $`4 G_{J_0}`$, $-12 a^2$, $`-4 c_r R_{J_0}`$, and $`-4 c_s s`$ cancel outright:

```math
H_{\mathcal{L}_{\alpha,\gamma}}(T)[V, V] = c^2\!\left(4\frac{I_2(T_\ast)}{\lVert T_\ast\rVert_F^2} - 6\frac{n-2}{n}\right) = \frac{\beta c^2}{2}\!\left(n - 4 - \frac{4}{\beta}\right).
```

*(For spin factors $`n = 2`$, $`T_\ast = 0`$ and the same identity reduces directly to $`4 G_{J_0} - 12 a^2 - 4 c_r R_{J_0} - 4 c_s s - \lambda_{\mathrm{rad}}`$; at undeformed $`\mathcal{L}_\star`$ with $`a = \frac{1}{\sqrt{2}}`$, $`G_{J_0} = 1`$, $`\rho = \frac{\beta}{2}`$, this gives $`4 - 6 - \beta = -(\beta + 2) = \frac{\beta}{2}(2 - 4 - 4/\beta)`$.)*
