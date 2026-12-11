import HarmonicCubic.Defs
import Mathlib.Analysis.Real.Sqrt

/-!
# Definitions for Appendix D: Conformal Trace Shifts, `α = 0` Lifts, and Fox Extensions

Pure definitions reused verbatim by `HarmonicCubic.Conformal` (proofs) and `Statement`
(frozen top-level theorem signatures). Kept separate from proofs so signatures and
definitions remain hash-lockable and auditable independently of tactics.
-/

namespace HarmonicCubic

open Finset

/-- Standard Euclidean inner product on `Fin m → ℝ`. -/
def inner1 {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, u i * v i

/-- Multiplication matrix slice along `w`: `(M_w)_{i, j} = ∑_t w_t T_{t, i, j}`. -/
def sliceMul {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (w : Fin m → ℝ) (i j : Fin m) : ℝ :=
  ∑ t : Fin m, w t * T t i j

/-- Associated cubic form `T(w, w, w) = ∑_{a, b, c} T_{a, b, c} w_a w_b w_c`. -/
def cubicForm {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (w : Fin m → ℝ) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, T a b c * w a * w b * w c

/-- Scalar multiple `c • T` of a 3-tensor. -/
def scale3 {m : ℕ} (c : ℝ) (T : Fin m → Fin m → Fin m → ℝ) (a b cIdx : Fin m) : ℝ :=
  c * T a b cIdx

/-- Linear combination `c₁ • T₁ + c₂ • T₂` of two 3-tensors. -/
def linComb3 {m : ℕ} (c₁ : ℝ) (T₁ : Fin m → Fin m → Fin m → ℝ)
    (c₂ : ℝ) (T₂ : Fin m → Fin m → Fin m → ℝ) (a b cIdx : Fin m) : ℝ :=
  c₁ * T₁ a b cIdx + c₂ * T₂ a b cIdx

/-- Unnormalized trace-shift symmetric 3-tensor `3 sym₃(w ⊗ I)`. -/
def traceShift3 {m : ℕ} (w : Fin m → ℝ) (a b c : Fin m) : ℝ :=
  w a * kron b c + w b * kron c a + w c * kron a b

/-- Conformal trace shift `T_σ = T + 3 σ sym₃(w ⊗ I)`. -/
def conformalShift {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (w : Fin m → ℝ) (σ : ℝ)
    (a b c : Fin m) : ℝ :=
  T a b c + σ * traceShift3 w a b c

/-- Harmonic projection `T_∘ = T - (3 / (m + 2)) sym₃(h(T) ⊗ I)`. -/
noncomputable def harmonicPart {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (a b c : Fin m) : ℝ :=
  conformalShift T (traceVec T) (-(1 / ((m : ℝ) + 2))) a b c

/-- Two-parameter quadratic curvature energy `L_{α, γ}(T)` (for `m ≥ 3`). -/
noncomputable def curvEnergy {m : ℕ} (α γ : ℝ) (T : Fin m → Fin m → Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * normSq4 (weyl T)
    + α * normSq2 (ricci0 T)
    + γ * (normSq1 (traceVec T) - normSq3 T) ^ 2

/-- Unit-sphere conformal lift `T(u, w) = √u · T₀ + √(1 - u) · W_w` with `W_w = (3(m+2))^{-1/2} (3 sym₃(w ⊗ I))`. -/
noncomputable def conformalLift {m : ℕ} (T₀ : Fin m → Fin m → Fin m → ℝ) (w : Fin m → ℝ) (u : ℝ)
    (a b c : Fin m) : ℝ :=
  Real.sqrt u * T₀ a b c
    + Real.sqrt (1 - u) * (1 / Real.sqrt (3 * ((m : ℝ) + 2))) * traceShift3 w a b c

/-- Zero-padding of a 3-tensor from `Fin n` to `Fin (n + 1)` along the last coordinate. -/
def padZero {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (a b c : Fin (n + 1)) : ℝ :=
  if ha : a.val < n then
    if hb : b.val < n then
      if hc : c.val < n then T ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ else 0
    else 0
  else 0

/-- Unit basis vector `e_{n}` (the last coordinate) on `Fin (n + 1)`. -/
def lastBasis (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  kron i (Fin.last n)

/-- Unit harmonic extension axis `H_e = (n(n+3))^{-1/2} ((n+3) e_n^{⊗3} - 3 sym₃(e_n ⊗ I))` on `Fin (n + 1)`. -/
noncomputable def foxExtAxis (n : ℕ) (a b c : Fin (n + 1)) : ℝ :=
  (1 / Real.sqrt ((n : ℝ) * ((n : ℝ) + 3))) *
    (((n : ℝ) + 3) * (lastBasis n a * lastBasis n b * lastBasis n c)
      - traceShift3 (lastBasis n) a b c)

/-- Unit-normalized Fox conformal extension `n → n + 1` (`arXiv:2004.12343v2`, Lemma `confextensionlemma`). -/
noncomputable def foxExtTensor {n : ℕ} (T₀ : Fin n → Fin n → Fin n → ℝ)
    (a b c : Fin (n + 1)) : ℝ :=
  linComb3
    (Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) - 1)) / ((n : ℝ) + 1)) (padZero T₀)
    (Real.sqrt ((n : ℝ) + 3) / ((n : ℝ) + 1)) (foxExtAxis n)
    a b c

/-- Orthogonal rank-1-spike spectrum `(1, …, 1, -(n - 1)) / √(n(n - 1))` centered at index `i₀`. -/
noncomputable def rankOneSpike {n : ℕ} (i₀ i : Fin n) : ℝ :=
  if i = i₀ then -(((n : ℝ) - 1) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1)))
  else 1 / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))

end HarmonicCubic
