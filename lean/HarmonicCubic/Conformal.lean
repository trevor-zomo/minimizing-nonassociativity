import HarmonicCubic.ConformalDefs
import HarmonicCubic.WeylIdentity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proofs for Appendix D: Conformal Trace Shifts, `α = 0` Lifts, and Fox Extensions

Closes the six frozen top-level theorems appended to `Statement.lean` without modifying
any definitions or signatures in `Defs.lean`, `ConformalDefs.lean`, or `Statement.lean`.
-/

namespace HarmonicCubic

open Finset

/-! ### Part 1: Conformal trace shift, curvature shift, and Weyl invariance -/

theorem traceShift3_isSym3 {m : ℕ} (w : Fin m → ℝ) : IsSym3 (traceShift3 w) where
  sym12 a b c := by simp only [traceShift3, kron_sym]; ring
  sym23 a b c := by simp only [traceShift3, kron_sym]; ring

theorem scale3_isSym3 {m : ℕ} (c : ℝ) {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T) :
    IsSym3 (scale3 c T) where
  sym12 a b d := by simp only [scale3, hT.sym12]
  sym23 a b d := by simp only [scale3, hT.sym23]

theorem linComb3_isSym3 {m : ℕ} (c₁ : ℝ) {T₁ : Fin m → Fin m → Fin m → ℝ} (h₁ : IsSym3 T₁)
    (c₂ : ℝ) {T₂ : Fin m → Fin m → Fin m → ℝ} (h₂ : IsSym3 T₂) :
    IsSym3 (linComb3 c₁ T₁ c₂ T₂) where
  sym12 a b d := by simp only [linComb3, h₁.sym12, h₂.sym12]
  sym23 a b d := by simp only [linComb3, h₁.sym23, h₂.sym23]

theorem conformalShift_isSym3 {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T)
    (w : Fin m → ℝ) (σ : ℝ) : IsSym3 (conformalShift T w σ) where
  sym12 a b c := by
    have hs := (traceShift3_isSym3 w).sym12 a b c
    simp only [conformalShift, hT.sym12, hs]
  sym23 a b c := by
    have hs := (traceShift3_isSym3 w).sym23 a b c
    simp only [conformalShift, hT.sym23, hs]

theorem sliceMul_sym {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T)
    (w : Fin m → ℝ) (i j : Fin m) : sliceMul T w i j = sliceMul T w j i := by
  unfold sliceMul
  exact sum_congr rfl fun t _ => by rw [hT.sym23 t i j]

theorem trace_sliceMul {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T)
    (w : Fin m → ℝ) : ∑ i : Fin m, sliceMul T w i i = inner1 (traceVec T) w := by
  unfold sliceMul inner1 traceVec
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, mul_comm]
  congr 1
  exact sum_congr rfl fun i _ => hT.cyc t i i

theorem traceVec_traceShift3 {m : ℕ} (w : Fin m → ℝ) (t : Fin m) :
    traceVec (traceShift3 w) t = ((m : ℝ) + 2) * w t := by
  unfold traceVec traceShift3
  simp_rw [kron_self, mul_one, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h1 : ∑ a : Fin m, w a * kron a t = w t := sum_mul_kron t w
  have h2 : ∑ a : Fin m, w a * kron t a = w t := sum_congr rfl (fun a _ => by rw [kron_sym]) |>.trans h1
  rw [h1, h2]
  ring

theorem traceVec_conformalShift {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ} (_hT : IsSym3 T)
    (w : Fin m → ℝ) (σ : ℝ) (t : Fin m) :
    traceVec (conformalShift T w σ) t = traceVec T t + ((m : ℝ) + 2) * σ * w t := by
  have hts := traceVec_traceShift3 w t
  unfold traceVec conformalShift at *
  simp_rw [sum_add_distrib, ← mul_sum, hts]
  ring

private theorem sum_T_mul_traceShift3 {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T)
    (w : Fin m → ℝ) (a b i j : Fin m) :
    ∑ t : Fin m, T a i t * traceShift3 w b t j =
      w b * T a i j + w j * T a i b + sliceMul T w a i * kron b j := by
  unfold traceShift3
  simp_rw [mul_add, sum_add_distrib]
  have h1 : ∑ t : Fin m, T a i t * (w b * kron t j) = w b * T a i j := by
    simp_rw [show ∀ t, T a i t * (w b * kron t j) = (w b * T a i t) * kron t j by intro t; ring]
    exact sum_mul_kron j (fun t => w b * T a i t)
  have h2 : ∑ t : Fin m, T a i t * (w t * kron j b) = sliceMul T w a i * kron b j := by
    rw [kron_sym j b, sliceMul, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [hT.sym13 a i t, hT.sym23 t i a]
    ring
  have h3 : ∑ t : Fin m, T a i t * (w j * kron b t) = w j * T a i b := by
    simp_rw [show ∀ t, T a i t * (w j * kron b t) = kron b t * (w j * T a i t) by intro t; ring]
    exact sum_kron_mul b (fun t => w j * T a i t)
  rw [h1, h2, h3]
  ring

private theorem sum_traceShift3_mul_T {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T)
    (w : Fin m → ℝ) (a b i j : Fin m) :
    ∑ t : Fin m, traceShift3 w a i t * T b t j =
      w a * T b i j + w i * T a b j + kron a i * sliceMul T w b j := by
  have h := sum_T_mul_traceShift3 hT w b a j i
  have hl : ∑ t : Fin m, traceShift3 w a i t * T b t j =
      ∑ t : Fin m, T b j t * traceShift3 w a t i := by
    refine sum_congr rfl fun t _ => ?_
    rw [mul_comm, hT.sym23 b t j, (traceShift3_isSym3 w).sym23 a i t]
  rw [hl, h, hT.sym23 b j i, hT.sym13 b j a, hT.sym23 a j b, kron_sym a i]
  ring

private theorem sum_traceShift3_mul_traceShift3 {m : ℕ} (w : Fin m → ℝ) (a b i j : Fin m) :
    ∑ t : Fin m, traceShift3 w a i t * traceShift3 w b t j =
      w a * w b * kron i j + w i * w j * kron a b
        + 2 * w a * w i * kron b j + 2 * w b * w j * kron a i
        + w a * w j * kron b i + w i * w b * kron a j
        + normSq1 w * kron a i * kron b j := by
  have heq : ∀ t : Fin m, traceShift3 w a i t * traceShift3 w b t j =
      kron i t * (w a * w b * kron t j)
      + kron i t * (w a * w t * kron b j)
      + kron i t * (w a * w j * kron b t)
      + kron a t * (w i * w b * kron t j)
      + kron a t * (w i * w t * kron b j)
      + kron a t * (w i * w j * kron b t)
      + kron t j * (w t * w b * kron a i)
      + (w t ^ 2) * (kron a i * kron b j)
      + kron b t * (w t * w j * kron a i) := by
    intro t; simp only [traceShift3, kron_sym]; ring
  have hkj : ∑ t : Fin m, kron t j * (w t * w b * kron a i) = w j * w b * kron a i := by
    simp_rw [kron_sym _ j]; exact sum_kron_mul j _
  have hsq : ∑ t : Fin m, w t ^ 2 * (kron a i * kron b j) = normSq1 w * (kron a i * kron b j) := by
    rw [← sum_mul]; rfl
  simp_rw [heq, sum_add_distrib, sum_kron_mul]
  rw [hkj, hsq, kron_sym b a]
  ring

theorem curv_conformalShift {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T)
    (w : Fin m → ℝ) (σ : ℝ) (a b i j : Fin m) :
    curv (conformalShift T w σ) a b i j =
      curv T a b i j + knId
        (fun p q => σ * sliceMul T w p q + σ ^ 2 * (w p * w q + (1 / 2 : ℝ) * normSq1 w * kron p q))
        a b i j := by
  have hexp : curv (conformalShift T w σ) a b i j =
      curv T a b i j
        + σ * (∑ t : Fin m, T a i t * traceShift3 w b t j)
        + σ * (∑ t : Fin m, traceShift3 w a i t * T b t j)
        - σ * (∑ t : Fin m, T b i t * traceShift3 w a t j)
        - σ * (∑ t : Fin m, traceShift3 w b i t * T a t j)
        + σ ^ 2 * (∑ t : Fin m, traceShift3 w a i t * traceShift3 w b t j)
        - σ ^ 2 * (∑ t : Fin m, traceShift3 w b i t * traceShift3 w a t j) := by
    unfold curv conformalShift
    simp_rw [mul_sum]
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [hexp,
      sum_T_mul_traceShift3 hT w a b i j,
      sum_traceShift3_mul_T hT w a b i j,
      sum_T_mul_traceShift3 hT w b a i j,
      sum_traceShift3_mul_T hT w b a i j,
      sum_traceShift3_mul_traceShift3 w a b i j,
      sum_traceShift3_mul_traceShift3 w b a i j]
  have h1 : T a i b = T b i a := hT.sym13 a i b
  have h2 : T b a j = T a b j := hT.sym12 b a j
  have h3 : kron b a = kron a b := kron_sym b a
  unfold knId
  rw [h1, h2, h3]
  ring

theorem ricci_knId {m : ℕ} (A : Fin m → Fin m → ℝ) (b j : Fin m) :
    ∑ a : Fin m, knId A a b a j = ((m : ℝ) - 2) * A b j + (∑ a : Fin m, A a a) * kron b j := by
  simp only [knId, kron_self, mul_one, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← sum_mul]
  have h1 : ∑ a : Fin m, A a j * kron b a = A b j := by
    simp_rw [show ∀ a, A a j * kron b a = kron b a * A a j by intro a; ring]
    exact sum_kron_mul b (fun a => A a j)
  have h2 : ∑ a : Fin m, kron a j * A b a = A b j := by
    simp_rw [kron_sym _ j]
    exact sum_kron_mul j (fun a => A b a)
  rw [h1, h2]
  ring

theorem ricci_conformalShift {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T)
    (w : Fin m → ℝ) (σ : ℝ) (b j : Fin m) :
    ricci (conformalShift T w σ) b j =
      ricci T b j
        + ((m : ℝ) - 2) * σ * sliceMul T w b j
        + ((m : ℝ) - 2) * σ ^ 2 * (w b * w j)
        + (σ * inner1 (traceVec T) w + (m : ℝ) * σ ^ 2 * normSq1 w) * kron b j := by
  let B : Fin m → Fin m → ℝ :=
    fun p q => σ * sliceMul T w p q + σ ^ 2 * (w p * w q + (1 / 2 : ℝ) * normSq1 w * kron p q)
  have htrB : ∑ a : Fin m, B a a =
      σ * inner1 (traceVec T) w + (1 + (m : ℝ) / 2) * σ ^ 2 * normSq1 w := by
    simp only [B, kron_self, mul_one, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, trace_sliceMul hT w]
    have hw : ∑ a : Fin m, w a * w a = normSq1 w := sum_congr rfl fun a _ => by rw [sq]
    rw [hw]
    ring
  unfold ricci
  simp_rw [curv_conformalShift hT w σ, sum_add_distrib]
  rw [ricci_knId B b j, htrB]
  simp only [B]
  ring

theorem scalarCurv_conformalShift {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T)
    (w : Fin m → ℝ) (σ : ℝ) :
    scalarCurv (conformalShift T w σ) =
      scalarCurv T
        + 2 * ((m : ℝ) - 1) * σ * inner1 (traceVec T) w
        + ((m : ℝ) - 1) * ((m : ℝ) + 2) * σ ^ 2 * normSq1 w := by
  unfold scalarCurv
  simp_rw [ricci_conformalShift hT w σ, kron_self, mul_one, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, trace_sliceMul hT w]
  have hw : ∑ b : Fin m, w b * w b = normSq1 w := sum_congr rfl fun b _ => by rw [sq]
  rw [hw]
  ring

theorem ricci0_conformalShift {m : ℕ} (hm : 3 ≤ m) {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsSym3 T) (w : Fin m → ℝ) (σ : ℝ) (b j : Fin m) :
    ricci0 (conformalShift T w σ) b j =
      ricci0 T b j
        + ((m : ℝ) - 2) * σ * (sliceMul T w b j - (inner1 (traceVec T) w / (m : ℝ)) * kron b j)
        + ((m : ℝ) - 2) * σ ^ 2 * (w b * w j - (normSq1 w / (m : ℝ)) * kron b j) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  unfold ricci0
  rw [ricci_conformalShift hT w σ, scalarCurv_conformalShift hT w σ]
  field_simp
  ring

theorem weyl_conformalShift {m : ℕ} (hm : 3 ≤ m) {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsSym3 T) (w : Fin m → ℝ) (σ : ℝ) (a b i j : Fin m) :
    weyl (conformalShift T w σ) a b i j = weyl T a b i j := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
    linarith
  have hm2 : (m : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
    linarith
  unfold weyl
  rw [curv_conformalShift hT w σ, scalarCurv_conformalShift hT w σ]
  unfold knId constCurv
  simp_rw [ricci0_conformalShift hm hT w σ]
  field_simp
  ring

theorem harmonicPart_isSym3 {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T) :
    IsSym3 (harmonicPart T) :=
  conformalShift_isSym3 hT _ _

theorem harmonicPart_isHarmonic {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T) :
    IsHarmonic (harmonicPart T) := by
  intro t
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  unfold harmonicPart
  rw [traceVec_conformalShift hT]
  field_simp
  ring

theorem weyl_harmonicPart {m : ℕ} (hm : 3 ≤ m) {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T)
    (a b i j : Fin m) : weyl (harmonicPart T) a b i j = weyl T a b i j :=
  weyl_conformalShift hm hT _ _ a b i j

/-! ### Part 2: Scaling of `weyl` and the exact `α = 0` conformal lift -/

theorem weyl_scale3 {m : ℕ} (c : ℝ) (T : Fin m → Fin m → Fin m → ℝ) (a b i j : Fin m) :
    weyl (scale3 c T) a b i j = c ^ 2 * weyl T a b i j := by
  have hc : ∀ p q r s, curv (scale3 c T) p q r s = c ^ 2 * curv T p q r s := by
    intro p q r s; unfold curv scale3; rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  have hr : ∀ p q, ricci (scale3 c T) p q = c ^ 2 * ricci T p q := by
    intro p q; unfold ricci; simp_rw [hc, ← mul_sum]
  have hs : scalarCurv (scale3 c T) = c ^ 2 * scalarCurv T := by
    unfold scalarCurv; simp_rw [hr, ← mul_sum]
  have hr0 : ∀ p q, ricci0 (scale3 c T) p q = c ^ 2 * ricci0 T p q := by
    intro p q; unfold ricci0; rw [hr, hs]; ring
  unfold weyl knId
  rw [hc, hs]
  simp_rw [hr0]
  ring

theorem normSq3_traceShift3 {m : ℕ} (w : Fin m → ℝ) :
    normSq3 (traceShift3 w) = 3 * ((m : ℝ) + 2) * normSq1 w := by
  have hexp : ∀ a b c : Fin m, traceShift3 w a b c ^ 2 =
      w a ^ 2 * kron b c ^ 2 + w b ^ 2 * kron c a ^ 2 + w c ^ 2 * kron a b ^ 2
        + 2 * (w a * w b * kron b c * kron c a)
        + 2 * (w b * w c * kron c a * kron a b)
        + 2 * (w c * w a * kron a b * kron b c) := by
    intro a b c; unfold traceShift3; ring
  have hs1 : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, w a ^ 2 * kron b c ^ 2 =
      (m : ℝ) * normSq1 w := by
    simp_rw [← mul_sum, sum_sum_kron_sq, ← sum_mul, normSq1, mul_comm]
  have hs2 : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, w b ^ 2 * kron c a ^ 2 =
      (m : ℝ) * normSq1 w := by
    rw [sum_comm]
    refine (sum_congr rfl fun b _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_).trans hs1
    rw [kron_sym c a]
  have hs3 : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, w c ^ 2 * kron a b ^ 2 =
      (m : ℝ) * normSq1 w := by
    have hinner : ∀ a b : Fin m, ∑ c : Fin m, w c ^ 2 * kron a b ^ 2 = normSq1 w * kron a b ^ 2 :=
      fun a b => (sum_mul _ _ _).symm
    simp_rw [hinner, ← mul_sum, sum_sum_kron_sq, mul_comm]
  have hc1 : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, w a * w b * kron b c * kron c a =
      normSq1 w := by
    have step : ∀ a b : Fin m, ∑ c : Fin m, w a * w b * kron b c * kron c a =
        kron b a * (w a * w b) := by
      intro a b
      simp_rw [show ∀ c, w a * w b * kron b c * kron c a = kron b c * (kron c a * (w a * w b)) by
        intro c; ring, sum_kron_mul]
    simp_rw [step]
    have step2 : ∀ a : Fin m, ∑ b : Fin m, kron b a * (w a * w b) = w a ^ 2 := by
      intro a; simp_rw [kron_sym _ a, sum_kron_mul]; ring
    simp_rw [step2]; rfl
  have hc2 : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, w b * w c * kron c a * kron a b =
      normSq1 w := by
    rw [sum_comm]
    refine (sum_congr rfl fun b _ => ?_).trans hc1
    rw [sum_comm]
  have hc3 : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, w c * w a * kron a b * kron b c =
      normSq1 w := by
    rw [← hc2, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
  have hsplit : normSq3 (traceShift3 w) =
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, w a ^ 2 * kron b c ^ 2)
      + (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, w b ^ 2 * kron c a ^ 2)
      + (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, w c ^ 2 * kron a b ^ 2)
      + 2 * (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, w a * w b * kron b c * kron c a)
      + 2 * (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, w b * w c * kron c a * kron a b)
      + 2 * (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, w c * w a * kron a b * kron b c) := by
    unfold normSq3
    simp_rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => hexp a b c
  rw [hsplit, hs1, hs2, hs3, hc1, hc2, hc3]
  ring

theorem inner3_harmonic_traceShift3 {m : ℕ} {T₀ : Fin m → Fin m → Fin m → ℝ}
    (hT₀ : IsSym3 T₀) (hH : IsHarmonic T₀) (w : Fin m → ℝ) :
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, T₀ a b c * traceShift3 w a b c = 0 := by
  unfold traceShift3
  simp_rw [mul_add, sum_add_distrib]
  have h1 : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, T₀ a b c * (w a * kron b c) = 0 := by
    refine sum_eq_zero fun a _ => ?_
    have : ∑ b : Fin m, ∑ c : Fin m, T₀ a b c * (w a * kron b c) = w a * traceVec T₀ a := by
      unfold traceVec
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp_rw [show ∀ c, T₀ a b c * (w a * kron b c) = kron b c * (w a * T₀ a b c) by intro c; ring,
        sum_kron_mul, hT₀.cyc a b b]
    rw [this, hH a, mul_zero]
  have h2 : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, T₀ a b c * (w b * kron c a) = 0 := by
    rw [sum_comm]
    refine (sum_congr rfl fun b _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_).trans h1
    rw [hT₀.sym12 a b c, kron_sym c a]
  have h3 : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, T₀ a b c * (w c * kron a b) = 0 := by
    refine (sum_congr rfl fun a _ => ?_).trans h2
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [hT₀.sym23 a b c, kron_sym a c]
  rw [h1, h2, h3, add_zero, add_zero]

theorem alpha_zero_conformal_lift {m : ℕ} (hm : 3 ≤ m)
    {T₀ : Fin m → Fin m → Fin m → ℝ} (hT₀ : IsSym3 T₀) (hH : IsHarmonic T₀)
    (hN : normSq3 T₀ = 1) {w : Fin m → ℝ} (hw : normSq1 w = 1) (γ : ℝ) :
    let k : ℝ := ((m : ℝ) + 2) / 3
    let u₀ : ℝ := ((m : ℝ) - 1) / ((m : ℝ) + 2)
    let W₀ : ℝ := (1 / 2 : ℝ) * normSq4 (weyl T₀)
    let uStar : ℝ := (γ * k ^ 2 / (W₀ + γ * k ^ 2)) * u₀
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      IsSym3 (conformalLift T₀ w u) ∧
      normSq3 (conformalLift T₀ w u) = 1 ∧
      normSq1 (traceVec (conformalLift T₀ w u)) = k * (1 - u) ∧
      curvEnergy 0 γ (conformalLift T₀ w u) = W₀ * u ^ 2 + γ * k ^ 2 * (u - u₀) ^ 2) ∧
    (0 < γ → 0 < W₀ →
      0 < uStar ∧ uStar < u₀ ∧ u₀ < 1 ∧
      normSq1 (traceVec (conformalLift T₀ w uStar)) = 1 + ((k - 1) * W₀) / (W₀ + γ * k ^ 2) ∧
      1 < normSq1 (traceVec (conformalLift T₀ w uStar)) ∧
      (∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≠ uStar →
        curvEnergy 0 γ (conformalLift T₀ w uStar) < curvEnergy 0 γ (conformalLift T₀ w u))) := by
  have hm3 : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hm2_pos : (0 : ℝ) < 3 * ((m : ℝ) + 2) := by linarith
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := by linarith
  intro k u₀ W₀ uStar
  have hmain : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      IsSym3 (conformalLift T₀ w u) ∧
      normSq3 (conformalLift T₀ w u) = 1 ∧
      normSq1 (traceVec (conformalLift T₀ w u)) = k * (1 - u) ∧
      curvEnergy 0 γ (conformalLift T₀ w u) = W₀ * u ^ 2 + γ * k ^ 2 * (u - u₀) ^ 2 := by
    intro u hu0 hu1
    set c : ℝ := Real.sqrt u
    set σ : ℝ := Real.sqrt (1 - u) * (1 / Real.sqrt (3 * ((m : ℝ) + 2)))
    have hlift : conformalLift T₀ w u = conformalShift (scale3 c T₀) w σ := rfl
    have hsym : IsSym3 (conformalLift T₀ w u) := by
      rw [hlift]; exact conformalShift_isSym3 (scale3_isSym3 c hT₀) w σ
    have hc2 : c ^ 2 = u := Real.sq_sqrt hu0
    have hσ2 : σ ^ 2 = (1 - u) / (3 * ((m : ℝ) + 2)) := by
      simp only [σ, mul_pow, one_div, inv_pow, one_pow, one_mul,
        Real.sq_sqrt (show 0 ≤ 1 - u by linarith),
        Real.sq_sqrt (le_of_lt hm2_pos), div_eq_mul_inv]
    have hnorm : normSq3 (conformalLift T₀ w u) = 1 := by
      have hsplit : normSq3 (conformalLift T₀ w u) =
          c ^ 2 * normSq3 T₀ + 2 * c * σ * (∑ a, ∑ b, ∑ d, T₀ a b d * traceShift3 w a b d)
            + σ ^ 2 * normSq3 (traceShift3 w) := by
        unfold normSq3 conformalLift
        simp_rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => by ring
      rw [hsplit, hN, inner3_harmonic_traceShift3 hT₀ hH w, normSq3_traceShift3 w, hw, hc2, hσ2]
      field_simp
      ring
    have htr : normSq1 (traceVec (conformalLift T₀ w u)) = k * (1 - u) := by
      have htv : ∀ t : Fin m, traceVec (conformalLift T₀ w u) t = ((m : ℝ) + 2) * σ * w t := by
        intro t
        rw [hlift, traceVec_conformalShift (scale3_isSym3 c hT₀) w σ t]
        have hsc : traceVec (scale3 c T₀) t = 0 := by
          unfold traceVec scale3; rw [← mul_sum]; change c * traceVec T₀ t = 0; rw [hH t, mul_zero]
        rw [hsc, zero_add]
      unfold normSq1
      simp_rw [htv, mul_pow, ← mul_sum]
      change ((m : ℝ) + 2) ^ 2 * σ ^ 2 * normSq1 w = k * (1 - u)
      rw [hw, hσ2]
      simp only [k]
      field_simp
    have hw4 : normSq4 (weyl (conformalLift T₀ w u)) = u ^ 2 * normSq4 (weyl T₀) := by
      unfold normSq4
      have hwe : ∀ a b i j, weyl (conformalLift T₀ w u) a b i j = u * weyl T₀ a b i j := by
        intro a b i j
        rw [hlift, weyl_conformalShift hm (scale3_isSym3 c hT₀) w σ a b i j, weyl_scale3, hc2]
      simp_rw [hwe, mul_pow, ← mul_sum]
    have hE : curvEnergy 0 γ (conformalLift T₀ w u) = W₀ * u ^ 2 + γ * k ^ 2 * (u - u₀) ^ 2 := by
      unfold curvEnergy
      rw [hw4, htr, hnorm, zero_mul, add_zero]
      simp only [W₀, k, u₀]
      field_simp
      ring
    exact ⟨hsym, hnorm, htr, hE⟩
  refine ⟨hmain, ?_⟩
  intro hγ hW₀
  have hk_gt : (1 : ℝ) < k := by simp only [k]; linarith
  have hk_pos : (0 : ℝ) < k := by linarith
  have hden : (0 : ℝ) < W₀ + γ * k ^ 2 := by positivity
  have hu₀_pos : (0 : ℝ) < u₀ := by simp only [u₀]; exact div_pos (by linarith) (by linarith)
  have hu₀_lt : u₀ < 1 := by
    simp only [u₀]; rw [div_lt_one (by linarith)]; linarith
  have huS_pos : 0 < uStar := by simp only [uStar]; positivity
  have huS_lt : uStar < u₀ := by
    simp only [uStar]
    have hfrac : γ * k ^ 2 / (W₀ + γ * k ^ 2) < 1 := by rw [div_lt_one hden]; linarith
    nlinarith
  have hS := hmain uStar (le_of_lt huS_pos) (le_of_lt (huS_lt.trans hu₀_lt))
  have htrS : normSq1 (traceVec (conformalLift T₀ w uStar)) =
      1 + ((k - 1) * W₀) / (W₀ + γ * k ^ 2) := by
    rw [hS.2.2.1]
    simp only [uStar, k, u₀]
    field_simp
    ring
  have htrS_gt : 1 < normSq1 (traceVec (conformalLift T₀ w uStar)) := by
    rw [htrS]
    have : 0 < ((k - 1) * W₀) / (W₀ + γ * k ^ 2) := by
      apply div_pos _ hden; nlinarith
    linarith
  refine ⟨huS_pos, huS_lt, hu₀_lt, htrS, htrS_gt, ?_⟩
  intro u hu0 hu1 hne
  have hU := hmain u hu0 hu1
  rw [hS.2.2.2, hU.2.2.2]
  have hdiff : (W₀ * u ^ 2 + γ * k ^ 2 * (u - u₀) ^ 2)
      - (W₀ * uStar ^ 2 + γ * k ^ 2 * (uStar - u₀) ^ 2) =
      (W₀ + γ * k ^ 2) * (u - uStar) ^ 2 := by
    simp only [uStar]
    field_simp
    ring
  have hsq : 0 < (u - uStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith

/-! ### Part 3: `Ric₀` norm law on harmonic Einstein cubics and rank-1-spike minimization -/

theorem normSq2_ricci0_conformalShift_einstein {m : ℕ} (hm : 3 ≤ m)
    {T₀ : Fin m → Fin m → Fin m → ℝ} (hT₀ : IsSym3 T₀) (hH : IsHarmonic T₀)
    (hG : ∀ b j : Fin m, gram T₀ b j = (1 / (m : ℝ)) * kron b j)
    {w : Fin m → ℝ} (hw : normSq1 w = 1) (c σ : ℝ) :
    normSq2 (ricci0 (conformalShift (scale3 c T₀) w σ)) =
      (((m : ℝ) - 2) * σ) ^ 2 *
        (c ^ 2 / (m : ℝ) + σ ^ 2 * (((m : ℝ) - 1) / (m : ℝ)) + 2 * c * σ * cubicForm T₀ w) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hsc_sym : IsSym3 (scale3 c T₀) := scale3_isSym3 c hT₀
  have hsc_har : IsHarmonic (scale3 c T₀) := fun t => by
    unfold traceVec scale3; rw [← mul_sum]; change c * traceVec T₀ t = 0; rw [hH t, mul_zero]
  have hsc_ric0 : ∀ b j : Fin m, ricci0 (scale3 c T₀) b j = 0 := by
    intro b j
    have hr : ricci T₀ b j = -(1 / (m : ℝ)) * kron b j := by
      rw [ricci_eq_neg_gram hT₀ hH, hG]; ring
    have hN : normSq3 T₀ = 1 := by
      rw [← trace_gram hT₀]
      simp_rw [hG, kron_self, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hs : scalarCurv T₀ = -1 := by rw [scalarCurv_eq_neg_normSq3 hT₀ hH, hN]
    have hric_sc : ricci (scale3 c T₀) b j = c ^ 2 * ricci T₀ b j := by
      unfold ricci curv scale3; rw [mul_sum]
      exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    have hsc_s : scalarCurv (scale3 c T₀) = c ^ 2 * scalarCurv T₀ := by
      have hric_all : ∀ p q : Fin m, ricci (scale3 c T₀) p q = c ^ 2 * ricci T₀ p q := by
        intro p q; unfold ricci curv scale3; rw [mul_sum]
        exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
      unfold scalarCurv; rw [mul_sum]; exact sum_congr rfl fun b _ => hric_all b b
    unfold ricci0
    rw [hric_sc, hsc_s, hr, hs]
    field_simp
    ring
  have hpt : ∀ b j : Fin m, ricci0 (conformalShift (scale3 c T₀) w σ) b j =
      ((m : ℝ) - 2) * σ * (c * sliceMul T₀ w b j + σ * (w b * w j - (1 / (m : ℝ)) * kron b j)) := by
    intro b j
    rw [ricci0_conformalShift hm hsc_sym w σ b j, hsc_ric0 b j, hw]
    have hi : inner1 (traceVec (scale3 c T₀)) w = 0 :=
      sum_eq_zero fun t _ => by rw [hsc_har t, zero_mul]
    have hsm : sliceMul (scale3 c T₀) w b j = c * sliceMul T₀ w b j := by
      unfold sliceMul scale3; rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    rw [hi, hsm]
    ring
  have hMw2 : normSq2 (sliceMul T₀ w) = 1 / (m : ℝ) := by
    unfold normSq2 sliceMul
    simp_rw [sq, sum_mul, mul_sum]
    have hswap : ∑ b : Fin m, ∑ j : Fin m, ∑ t : Fin m, ∑ u : Fin m,
          w t * T₀ t b j * (w u * T₀ u b j) =
        ∑ t : Fin m, ∑ u : Fin m, w t * w u * gram T₀ t u := by
      trans (∑ t : Fin m, ∑ u : Fin m, ∑ b : Fin m, ∑ j : Fin m,
          w t * T₀ t b j * (w u * T₀ u b j))
      · simp_rw [← sum_product']
        refine sum_nbij (fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1))
          (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro x _ y _ h; simp only [Prod.mk.injEq] at h
          ext <;> simp [h]
        · intro y _; exact ⟨(y.2.2.1, y.2.2.2, y.1, y.2.1), mem_univ _, rfl⟩
      · refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
        unfold gram; simp_rw [mul_sum]
        exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by
          rw [hT₀.cyc u b j]; ring
    rw [hswap]
    simp_rw [hG, show ∀ t u, w t * w u * (1 / (m : ℝ) * kron t u) =
      kron t u * (1 / (m : ℝ) * (w t * w u)) by intro t u; ring, sum_kron_mul, ← mul_sum, ← sq]
    change 1 / (m : ℝ) * normSq1 w = 1 / (m : ℝ)
    rw [hw, mul_one]
  have htrMw : ∑ b : Fin m, sliceMul T₀ w b b = 0 := by
    rw [trace_sliceMul hT₀ w]
    exact sum_eq_zero fun t _ => by rw [hH t, zero_mul]
  have hcross : ∑ b : Fin m, ∑ j : Fin m,
      sliceMul T₀ w b j * (w b * w j - (1 / (m : ℝ)) * kron b j) = cubicForm T₀ w := by
    simp_rw [mul_sub, sum_sub_distrib]
    have h1 : ∑ b : Fin m, ∑ j : Fin m, sliceMul T₀ w b j * (w b * w j) = cubicForm T₀ w := by
      unfold sliceMul cubicForm
      simp_rw [sum_mul]
      rw [sum_comm]
      trans (∑ t : Fin m, ∑ b : Fin m, ∑ j : Fin m, w t * T₀ t b j * (w b * w j))
      · simp_rw [← sum_product']
        refine sum_nbij (fun p => (p.2.2, p.2.1, p.1))
          (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro x _ y _ h; simp only [Prod.mk.injEq] at h; ext <;> simp [h]
        · intro y _; exact ⟨(y.2.2, y.2.1, y.1), mem_univ _, rfl⟩
      · exact sum_congr rfl fun t _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring
    have h2 : ∑ b : Fin m, ∑ j : Fin m, sliceMul T₀ w b j * (1 / (m : ℝ) * kron b j) = 0 := by
      simp_rw [show ∀ b j, sliceMul T₀ w b j * (1 / (m : ℝ) * kron b j) =
        kron b j * (1 / (m : ℝ) * sliceMul T₀ w b j) by intro b j; ring, sum_kron_mul,
        ← mul_sum, htrMw, mul_zero]
    rw [h1, h2, sub_zero]
  have hproj : ∑ b : Fin m, ∑ j : Fin m, (w b * w j - (1 / (m : ℝ)) * kron b j) ^ 2 =
      ((m : ℝ) - 1) / (m : ℝ) := by
    have he : ∀ b j : Fin m, (w b * w j - (1 / (m : ℝ)) * kron b j) ^ 2 =
        w b ^ 2 * w j ^ 2 - (2 / (m : ℝ)) * (kron b j * (w b * w j))
          + (1 / (m : ℝ)) ^ 2 * kron b j ^ 2 := by intro b j; ring
    simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_kron_mul, sum_sum_kron_sq, ← sq]
    have hww : ∑ b : Fin m, w b ^ 2 * normSq1 w = 1 := by
      rw [← sum_mul]; change normSq1 w * normSq1 w = 1; rw [hw, mul_one]
    change ∑ b : Fin m, w b ^ 2 * normSq1 w - 2 / (m : ℝ) * normSq1 w
      + (1 / (m : ℝ)) ^ 2 * (m : ℝ) = _
    rw [hww, hw]
    field_simp
    ring
  unfold normSq2
  simp_rw [hpt, mul_pow, ← mul_sum]
  congr 1
  have he : ∀ b j : Fin m,
      (c * sliceMul T₀ w b j + σ * (w b * w j - (1 / (m : ℝ)) * kron b j)) ^ 2 =
      c ^ 2 * sliceMul T₀ w b j ^ 2
        + σ ^ 2 * (w b * w j - (1 / (m : ℝ)) * kron b j) ^ 2
        + 2 * c * σ * (sliceMul T₀ w b j * (w b * w j - (1 / (m : ℝ)) * kron b j)) := by
    intro b j; ring
  simp_rw [he, sum_add_distrib, ← mul_sum]
  change c ^ 2 * normSq2 (sliceMul T₀ w)
    + σ ^ 2 * (∑ b, ∑ j, (w b * w j - 1 / (m : ℝ) * kron b j) ^ 2)
    + 2 * c * σ * (∑ b, ∑ j, sliceMul T₀ w b j * (w b * w j - 1 / (m : ℝ) * kron b j)) = _
  rw [hMw2, hproj, hcross]
  ring

private theorem sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∀ i j : α, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := fun _ _ => by ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  have h1 : ∑ i ∈ s, ∑ _j ∈ s, f i ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by simp [← mul_sum]
  have h2 : ∑ _i ∈ s, ∑ j ∈ s, f j ^ 2 = (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 := by simp
  have h3 : ∑ i ∈ s, f i * ∑ j ∈ s, f j = (∑ i ∈ s, f i) ^ 2 := by rw [← sum_mul, sq]
  rw [h1, h2, h3] at h
  linarith

theorem rank_one_spike_cube_min {n : ℕ} (hn : 3 ≤ n) {lam : Fin n → ℝ}
    (htr : ∑ i : Fin n, lam i = 0) (hnrm : ∑ i : Fin n, lam i ^ 2 = 1) :
    -(((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) ≤ ∑ i : Fin n, lam i ^ 3 ∧
    (∑ i : Fin n, lam i ^ 3 = -(((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) ↔
      ∃ i₀ : Fin n, lam = rankOneSpike i₀) := by
  have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hnn1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  set r : ℝ := Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnn1
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr2 : r ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := Real.sq_sqrt (le_of_lt hnn1)
  set a : ℝ := 1 / r
  set b : ℝ := -(((n : ℝ) - 1) / r)
  have hlb : ∀ i : Fin n, b ≤ lam i := by
    intro i
    have hs1 : ∑ j ∈ univ.erase i, lam j = -lam i := by
      have := Finset.add_sum_erase univ lam (mem_univ i)
      linarith
    have hs2 : ∑ j ∈ univ.erase i, lam j ^ 2 = 1 - lam i ^ 2 := by
      have := Finset.add_sum_erase univ (fun j => lam j ^ 2) (mem_univ i)
      linarith
    have hcard : ((univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]
      simp
    have hcs := sq_sum_le_card_mul_sum_sq (univ.erase i) lam
    rw [hs1, hs2, hcard] at hcs
    have hsq : lam i ^ 2 ≤ b ^ 2 := by
      have hb2 : b ^ 2 = ((n : ℝ) - 1) / (n : ℝ) := by
        simp only [b, neg_sq, div_pow, hr2]; field_simp
      rw [hb2]
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hb_neg : b < 0 := by simp only [b]; exact neg_lt_zero.mpr (div_pos (by linarith) hr_pos)
    nlinarith
  have hsos : ∑ i : Fin n, (lam i - a) ^ 2 * (lam i - b) =
      ∑ i : Fin n, lam i ^ 3 + ((n : ℝ) - 2) / r := by
    have he : ∀ i : Fin n, (lam i - a) ^ 2 * (lam i - b) =
        lam i ^ 3 - (2 * a + b) * lam i ^ 2 + (a ^ 2 + 2 * a * b) * lam i - a ^ 2 * b := by
      intro i; ring
    simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, htr, hnrm]
    have h1 : -(2 * a + b) = ((n : ℝ) - 3) / r := by simp only [a, b]; field_simp; ring
    have h2 : -((n : ℝ) * (a ^ 2 * b)) = 1 / r := by
      simp only [a, b]
      have hr3 : r ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := hr2
      field_simp
      linarith
    have h3 : (a ^ 2 + 2 * a * b) * 0 = 0 := mul_zero _
    rw [mul_one, h3, add_zero]
    rw [show ∑ i : Fin n, lam i ^ 3 - (2 * a + b) - a ^ 2 * ((n : ℝ) * b) =
        ∑ i : Fin n, lam i ^ 3 + -(2 * a + b) + -((n : ℝ) * (a ^ 2 * b)) by ring, h1, h2]
    ring
  have hterm_nn : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ (lam i - a) ^ 2 * (lam i - b) := by
    intro i _; exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hlb i))
  have hge : -(((n : ℝ) - 2) / r) ≤ ∑ i : Fin n, lam i ^ 3 := by
    have := sum_nonneg hterm_nn
    linarith
  refine ⟨hge, ?_⟩
  constructor
  · intro heq
    have hsum0 : ∑ i : Fin n, (lam i - a) ^ 2 * (lam i - b) = 0 := by linarith
    have hall := (sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
    have hdich : ∀ i : Fin n, lam i = a ∨ lam i = b := by
      intro i
      have hi := mul_eq_zero.mp (hall i (mem_univ i))
      rcases hi with h1 | h2
      · left; exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
      · right; exact sub_eq_zero.mp h2
    have hex : ∃ i₀ : Fin n, lam i₀ = b := by
      by_contra hno
      push Not at hno
      have ha_all : ∀ i : Fin n, lam i = a := fun i => (hdich i).resolve_right (hno i)
      simp_rw [ha_all, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
      have : 0 < (n : ℝ) * a := mul_pos (by linarith) (div_pos one_pos hr_pos)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨i₀, funext fun i => ?_⟩
    simp only [rankOneSpike]
    split_ifs with h
    · subst h; exact hi₀
    · refine (hdich i).resolve_right fun hi => ?_
      have hpair : lam i₀ ^ 2 + lam i ^ 2 ≤ ∑ j : Fin n, lam j ^ 2 := by
        have hsub : ({i₀, i} : Finset (Fin n)) ⊆ univ := subset_univ _
        have hle := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => sq_nonneg (lam j))
        rwa [sum_pair (Ne.symm h)] at hle
      have hb2 : b ^ 2 = ((n : ℝ) - 1) / (n : ℝ) := by
        simp only [b, neg_sq, div_pow, hr2]; field_simp
      rw [hi₀, hi, hb2, hnrm] at hpair
      rw [← add_div, div_le_one (by linarith)] at hpair
      linarith
  · rintro ⟨i₀, rfl⟩
    have hsum0 : ∑ i : Fin n, (rankOneSpike i₀ i - a) ^ 2 * (rankOneSpike i₀ i - b) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      simp only [rankOneSpike]
      split_ifs <;> simp [a, b, r]
    linarith

/-! ### Part 4: Fox's conformal extension `n → n + 1` is never critical when `W(T₀) ≠ 0` -/

private lemma padZero_castSucc {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (a b c : Fin n) :
    padZero T a.castSucc b.castSucc c.castSucc = T a b c := by
  simp [padZero, a.isLt, b.isLt, c.isLt]

private lemma padZero_last1 {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (b c : Fin (n + 1)) :
    padZero T (Fin.last n) b c = 0 := by simp [padZero]

private lemma padZero_last2 {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (a c : Fin (n + 1)) :
    padZero T a (Fin.last n) c = 0 := by simp [padZero]

private lemma padZero_last3 {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (a b : Fin (n + 1)) :
    padZero T a b (Fin.last n) = 0 := by simp [padZero]

private lemma padZero_isSym3 {n : ℕ} {T : Fin n → Fin n → Fin n → ℝ} (hT : IsSym3 T) :
    IsSym3 (padZero T) where
  sym12 a b c := by
    unfold padZero
    split_ifs <;> simp_all [hT.sym12]
  sym23 a b c := by
    unfold padZero
    split_ifs <;> simp_all [hT.sym23]

private lemma padZero_isHarmonic {n : ℕ} {T : Fin n → Fin n → Fin n → ℝ} (hH : IsHarmonic T) :
    IsHarmonic (padZero T) := by
  refine Fin.lastCases ?_ fun t => ?_
  · simp [traceVec, padZero_last3]
  · unfold traceVec
    rw [Fin.sum_univ_castSucc, padZero_last1, add_zero]
    simp_rw [padZero_castSucc]
    exact hH t

private lemma normSq3_padZero {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) :
    normSq3 (padZero T) = normSq3 T := by
  unfold normSq3
  rw [Fin.sum_univ_castSucc]
  simp_rw [padZero_last1, zero_pow two_ne_zero, sum_const_zero, add_zero]
  refine sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp_rw [padZero_last2, zero_pow two_ne_zero, sum_const_zero, add_zero]
  refine sum_congr rfl fun b _ => ?_
  rw [Fin.sum_univ_castSucc, padZero_last3, zero_pow two_ne_zero, add_zero]
  simp_rw [padZero_castSucc]

private lemma lastBasis_castSucc {n : ℕ} (i : Fin n) : lastBasis n i.castSucc = 0 := by
  simp [lastBasis, kron, Fin.castSucc_ne_last]

private lemma lastBasis_last (n : ℕ) : lastBasis n (Fin.last n) = 1 := by
  simp [lastBasis, kron]

private lemma normSq1_lastBasis (n : ℕ) : normSq1 (lastBasis n) = 1 := by
  unfold normSq1
  rw [Fin.sum_univ_castSucc]
  simp [lastBasis_castSucc, lastBasis_last]

private lemma foxExtAxis_isSym3 (n : ℕ) : IsSym3 (foxExtAxis n) where
  sym12 a b c := by
    have hs := (traceShift3_isSym3 (lastBasis n)).sym12 a b c
    simp only [foxExtAxis, hs]; ring
  sym23 a b c := by
    have hs := (traceShift3_isSym3 (lastBasis n)).sym23 a b c
    simp only [foxExtAxis, hs]; ring

private lemma foxExtAxis_isHarmonic (n : ℕ) : IsHarmonic (foxExtAxis n) := by
  intro t
  unfold traceVec foxExtAxis
  simp_rw [← mul_sum, sum_sub_distrib, ← mul_sum]
  have hts : ∑ a : Fin (n + 1), traceShift3 (lastBasis n) a a t =
      (((n + 1 : ℕ) : ℝ) + 2) * lastBasis n t := traceVec_traceShift3 (lastBasis n) t
  rw [hts]
  have he : ∑ a : Fin (n + 1), lastBasis n a * lastBasis n a * lastBasis n t = lastBasis n t := by
    rw [← sum_mul]
    have : ∑ a : Fin (n + 1), lastBasis n a * lastBasis n a = 1 := by
      simp_rw [← sq]; exact normSq1_lastBasis n
    rw [this, one_mul]
  rw [he, Nat.cast_add, Nat.cast_one]
  ring

private lemma normSq3_foxExtAxis {n : ℕ} (hn : 1 ≤ n) : normSq3 (foxExtAxis n) = 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 3) := by positivity
  set s : ℝ := 1 / Real.sqrt ((n : ℝ) * ((n : ℝ) + 3))
  have hs2 : s ^ 2 = 1 / ((n : ℝ) * ((n : ℝ) + 3)) := by
    simp only [s, one_div, inv_pow, Real.sq_sqrt (le_of_lt hpos)]
  have hent : ∀ a b c : Fin (n + 1), foxExtAxis n a b c ^ 2 = s ^ 2 * (
      ((n : ℝ) + 3) ^ 2 * (lastBasis n a ^ 2 * lastBasis n b ^ 2 * lastBasis n c ^ 2)
      - 2 * ((n : ℝ) + 3) * (lastBasis n a * lastBasis n b * lastBasis n c *
          traceShift3 (lastBasis n) a b c)
      + traceShift3 (lastBasis n) a b c ^ 2) := by
    intro a b c; simp only [foxExtAxis]; ring
  have h1 : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
      lastBasis n a ^ 2 * lastBasis n b ^ 2 * lastBasis n c ^ 2 = 1 := by
    have hn1b : ∑ i : Fin (n + 1), lastBasis n i ^ 2 = 1 := normSq1_lastBasis n
    simp_rw [← mul_sum, hn1b, mul_one]
    simp_rw [← mul_sum, hn1b, mul_one]
    exact hn1b
  have h2 : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
      lastBasis n a * lastBasis n b * lastBasis n c * traceShift3 (lastBasis n) a b c = 3 := by
    rw [Fin.sum_univ_castSucc]
    simp_rw [lastBasis_castSucc, zero_mul, sum_const_zero, zero_add]
    rw [Fin.sum_univ_castSucc]
    simp_rw [lastBasis_castSucc, mul_zero, zero_mul, sum_const_zero, zero_add]
    rw [Fin.sum_univ_castSucc]
    simp [lastBasis_castSucc, lastBasis_last, traceShift3, kron_self]
    norm_num
  have hsplit : normSq3 (foxExtAxis n) =
      s ^ 2 * (((n : ℝ) + 3) ^ 2 * (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
          lastBasis n a ^ 2 * lastBasis n b ^ 2 * lastBasis n c ^ 2)
        - 2 * ((n : ℝ) + 3) * (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
          lastBasis n a * lastBasis n b * lastBasis n c * traceShift3 (lastBasis n) a b c)
        + normSq3 (traceShift3 (lastBasis n))) := by
    rw [normSq3, normSq3]
    simp only [hent, ← mul_sum, sum_sub_distrib, sum_add_distrib]
  rw [hsplit, h1, h2, normSq3_traceShift3 (lastBasis n), normSq1_lastBasis, Nat.cast_add,
    Nat.cast_one, hs2]
  field_simp
  ring

private lemma inner3_padZero_foxExtAxis {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) :
    ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
      padZero T a b c * foxExtAxis n a b c = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp_rw [padZero_last1, zero_mul, sum_const_zero, add_zero]
  refine sum_eq_zero fun a _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp_rw [padZero_last2, zero_mul, sum_const_zero, add_zero]
  refine sum_eq_zero fun b _ => ?_
  rw [Fin.sum_univ_castSucc, padZero_last3, zero_mul, add_zero]
  refine sum_eq_zero fun c _ => ?_
  simp [foxExtAxis, traceShift3, lastBasis_castSucc]

private lemma normSq3_linComb_pad_axis {n : ℕ} (hn : 1 ≤ n)
    {T₀ : Fin n → Fin n → Fin n → ℝ} (hN : normSq3 T₀ = 1) (c s : ℝ) :
    normSq3 (linComb3 c (padZero T₀) s (foxExtAxis n)) = c ^ 2 + s ^ 2 := by
  unfold normSq3 linComb3
  have he : ∀ a b d : Fin (n + 1), (c * padZero T₀ a b d + s * foxExtAxis n a b d) ^ 2 =
      c ^ 2 * padZero T₀ a b d ^ 2
        + 2 * c * s * (padZero T₀ a b d * foxExtAxis n a b d)
        + s ^ 2 * foxExtAxis n a b d ^ 2 := fun _ _ _ => by ring
  simp_rw [he, sum_add_distrib, ← mul_sum]
  change c ^ 2 * normSq3 (padZero T₀)
    + 2 * c * s * (∑ a, ∑ b, ∑ d, padZero T₀ a b d * foxExtAxis n a b d)
    + s ^ 2 * normSq3 (foxExtAxis n) = c ^ 2 + s ^ 2
  rw [normSq3_padZero, hN, inner3_padZero_foxExtAxis, normSq3_foxExtAxis hn]
  ring

private lemma normSq4_weyl_padZero_einstein {n : ℕ} (hn : 3 ≤ n)
    {T₀ : Fin n → Fin n → Fin n → ℝ} (hT₀ : IsSym3 T₀) (hH : IsHarmonic T₀)
    (hG : ∀ b j : Fin n, gram T₀ b j = (1 / (n : ℝ)) * kron b j) :
    normSq4 (weyl (padZero T₀)) = normSq4 (weyl T₀) := by
  have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hN : normSq3 T₀ = 1 := by
    rw [← trace_gram hT₀]
    simp_rw [hG, kron_self, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsymp : IsSym3 (padZero T₀) := padZero_isSym3 hT₀
  have hharp : IsHarmonic (padZero T₀) := padZero_isHarmonic hH
  have hcurv : ∀ a b i j : Fin (n + 1), curv (padZero T₀) a b i j =
      if ha : a.val < n then if hb : b.val < n then if hi : i.val < n then if hj : j.val < n then
        curv T₀ ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 else 0 else 0 := by
    intro a b i j
    unfold curv
    rw [Fin.sum_univ_castSucc, padZero_last3, padZero_last2]
    have hrem : ∑ t : Fin n,
        (padZero T₀ a i t.castSucc * padZero T₀ b t.castSucc j -
         padZero T₀ b i t.castSucc * padZero T₀ a t.castSucc j) =
        if ha : a.val < n then if hb : b.val < n then if hi : i.val < n then if hj : j.val < n then
          curv T₀ ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 else 0 else 0 := by
      split_ifs with ha hb hi hj
      · unfold curv
        exact sum_congr rfl fun t _ => by simp [padZero, ha, hb, hi, hj, t.isLt]
      all_goals exact sum_eq_zero fun t _ => by simp [padZero, *]
    simp only [padZero_last3, zero_mul, sub_self, add_zero]
    exact hrem
  have hce : commEnergy (padZero T₀) = commEnergy T₀ := by
    unfold commEnergy normSq4
    congr 1
    rw [Fin.sum_univ_castSucc]
    have hl1 : ∀ b i j, curv (padZero T₀) (Fin.last n) b i j = 0 := fun b i j => by simp [hcurv]
    have hl2 : ∀ (a : Fin n) i j, curv (padZero T₀) a.castSucc (Fin.last n) i j = 0 := fun a i j => by simp [hcurv]
    have hl3 : ∀ (a b : Fin n) j, curv (padZero T₀) a.castSucc b.castSucc (Fin.last n) j = 0 := fun a b j => by simp [hcurv]
    have hl4 : ∀ (a b i : Fin n), curv (padZero T₀) a.castSucc b.castSucc i.castSucc (Fin.last n) = 0 := fun a b i => by simp [hcurv]
    simp_rw [hl1, zero_pow two_ne_zero, sum_const_zero, add_zero]
    refine sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_castSucc]
    simp_rw [hl2, zero_pow two_ne_zero, sum_const_zero, add_zero]
    refine sum_congr rfl fun b _ => ?_
    rw [Fin.sum_univ_castSucc]
    simp_rw [hl3, zero_pow two_ne_zero, sum_const_zero, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_castSucc, hl4, zero_pow two_ne_zero, add_zero]
    refine sum_congr rfl fun j _ => ?_
    simp [hcurv, a.isLt, b.isLt, i.isLt, j.isLt]
  have hgp_cc : ∀ b j : Fin n, gram (padZero T₀) b.castSucc j.castSucc = (1 / (n : ℝ)) * kron b j := by
    intro b j
    rw [← hG b j]
    unfold gram
    rw [Fin.sum_univ_castSucc]
    simp_rw [padZero_last2, zero_mul, sum_const_zero, add_zero]
    refine sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_castSucc, padZero_last3, zero_mul, add_zero]
    simp_rw [padZero_castSucc]
  have hgp_l1 : ∀ j : Fin (n + 1), gram (padZero T₀) (Fin.last n) j = 0 := fun j => by
    simp [gram, padZero_last1]
  have hgp_l2 : ∀ b : Fin (n + 1), gram (padZero T₀) b (Fin.last n) = 0 := fun b => by
    simp [gram, padZero_last3]
  have hsp : scalarCurv (padZero T₀) = -1 := by
    rw [scalarCurv_eq_neg_normSq3 hsymp hharp, normSq3_padZero, hN]
  have hs0 : scalarCurv T₀ = -1 := by rw [scalarCurv_eq_neg_normSq3 hT₀ hH, hN]
  have hr0_0 : normSq2 (ricci0 T₀) = 0 := by
    refine sum_eq_zero fun b _ => sum_eq_zero fun j _ => ?_
    unfold ricci0
    rw [ricci_eq_neg_gram hT₀ hH, hG, hs0]
    have : -(1 / (n : ℝ) * kron b j) - -1 / (n : ℝ) * kron b j = 0 := by ring
    rw [this, zero_pow two_ne_zero]
  have hr0_p : normSq2 (ricci0 (padZero T₀)) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
    unfold normSq2
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j : Fin (n + 1), ricci0 (padZero T₀) (Fin.last n) j ^ 2 =
        1 / ((n : ℝ) + 1) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have h0 : ∀ j : Fin n, ricci0 (padZero T₀) (Fin.last n) j.castSucc = 0 := by
        intro j; unfold ricci0
        rw [ricci_eq_neg_gram hsymp hharp, hgp_l1]
        have hk : kron (Fin.last n) j.castSucc = 0 := if_neg (Fin.castSucc_ne_last j).symm
        rw [hk]; ring
      simp_rw [h0, zero_pow two_ne_zero, sum_const_zero, zero_add]
      unfold ricci0
      rw [ricci_eq_neg_gram hsymp hharp, hgp_l1, hsp, kron_self, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hbody : ∑ b : Fin n, ∑ j : Fin (n + 1), ricci0 (padZero T₀) b.castSucc j ^ 2 =
        1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) := by
      have hrow : ∀ b : Fin n, ∑ j : Fin (n + 1), ricci0 (padZero T₀) b.castSucc j ^ 2 =
          1 / ((n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
        intro b
        rw [Fin.sum_univ_castSucc]
        have hl : ricci0 (padZero T₀) b.castSucc (Fin.last n) = 0 := by
          unfold ricci0; rw [ricci_eq_neg_gram hsymp hharp, hgp_l2]
          have hk : kron b.castSucc (Fin.last n) = 0 := if_neg (Fin.castSucc_ne_last b)
          rw [hk]; ring
        rw [hl, zero_pow two_ne_zero, add_zero]
        have he : ∀ j : Fin n, ricci0 (padZero T₀) b.castSucc j.castSucc ^ 2 =
            (1 / ((n : ℝ) * ((n : ℝ) + 1))) ^ 2 * kron b j ^ 2 := by
          intro j; unfold ricci0
          rw [ricci_eq_neg_gram hsymp hharp, hgp_cc, hsp, Nat.cast_add, Nat.cast_one]
          have hk : kron b.castSucc j.castSucc = kron b j := by simp [kron]
          rw [hk]; field_simp; ring
        simp_rw [he, ← mul_sum, sum_kron_sq, mul_one]
        field_simp
      simp_rw [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hlast, hbody]
    field_simp
    ring
  have hw0 := commEnergy_eq_weyl_ricci_scalar hn hT₀
  have hwp := commEnergy_eq_weyl_ricci_scalar (by omega : 3 ≤ n + 1) hsymp
  have htr0 : normSq1 (traceVec T₀) = 0 := sum_eq_zero fun t _ => by rw [hH t]; simp
  have htrp : normSq1 (traceVec (padZero T₀)) = 0 := sum_eq_zero fun t _ => by rw [hharp t]; simp
  rw [normSq3_padZero, hN, htrp, hr0_p, Nat.cast_add, Nat.cast_one] at hwp
  rw [hN, htr0, hr0_0] at hw0
  rw [hce] at hwp
  have hcancel : 2 / ((n : ℝ) + 1 - 2) * (1 / ((n : ℝ) * ((n : ℝ) + 1)))
      + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1)) * (1 - 0) ^ 2 =
      1 / ((n : ℝ) * ((n : ℝ) - 1)) * (1 - 0) ^ 2 := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1' : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn2' : (n : ℝ) + 1 ≠ 0 := by linarith
    have hnm1 : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
    have hnm2 : (n : ℝ) + 1 - 2 = (n : ℝ) - 1 := by ring
    rw [hnm1, hnm2]
    field_simp
    ring
  linarith

private lemma gram_linComb_pad_axis {n : ℕ} (hn : 1 ≤ n)
    {T₀ : Fin n → Fin n → Fin n → ℝ} (hT₀ : IsSym3 T₀) (hH : IsHarmonic T₀)
    (hG : ∀ b j : Fin n, gram T₀ b j = (1 / (n : ℝ)) * kron b j) (c s : ℝ) :
    let T := linComb3 c (padZero T₀) s (foxExtAxis n)
    (∀ b j : Fin n, gram T b.castSucc j.castSucc =
      (c ^ 2 / (n : ℝ) + 2 * s ^ 2 / ((n : ℝ) * ((n : ℝ) + 3))) * kron b j) ∧
    (∀ b : Fin n, gram T b.castSucc (Fin.last n) = 0) ∧
    (∀ j : Fin n, gram T (Fin.last n) j.castSucc = 0) ∧
    gram T (Fin.last n) (Fin.last n) = s ^ 2 * ((n : ℝ) + 1) / ((n : ℝ) + 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set r : ℝ := 1 / Real.sqrt ((n : ℝ) * ((n : ℝ) + 3))
  have hr2 : r ^ 2 = 1 / ((n : ℝ) * ((n : ℝ) + 3)) := by
    simp only [r, one_div, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n * (n + 3))]
  have hfe_ccc : ∀ a b d : Fin n, foxExtAxis n a.castSucc b.castSucc d.castSucc = 0 := fun _ _ _ => by
    simp [foxExtAxis, traceShift3, lastBasis_castSucc]
  have hfe_ccl : ∀ a b : Fin n, foxExtAxis n a.castSucc b.castSucc (Fin.last n) = -r * kron a b := by
    intro a b; unfold foxExtAxis traceShift3 kron
    simp [lastBasis_castSucc, lastBasis_last, r]
    split_ifs <;> ring
  have hfe_clc : ∀ a b : Fin n, foxExtAxis n a.castSucc (Fin.last n) b.castSucc = -r * kron a b := by
    intro a b; rw [(foxExtAxis_isSym3 n).sym23]; exact hfe_ccl a b
  have hfe_lcc : ∀ a b : Fin n, foxExtAxis n (Fin.last n) a.castSucc b.castSucc = -r * kron a b := by
    intro a b; rw [(foxExtAxis_isSym3 n).sym12]; exact hfe_clc a b
  have hfe_cll : ∀ a : Fin n, foxExtAxis n a.castSucc (Fin.last n) (Fin.last n) = 0 := fun a => by
    unfold foxExtAxis traceShift3
    have hk1 : kron a.castSucc (Fin.last n) = 0 := if_neg (Fin.castSucc_ne_last a)
    have hk2 : kron (Fin.last n) a.castSucc = 0 := if_neg (Fin.castSucc_ne_last a).symm
    rw [lastBasis_castSucc, lastBasis_last, hk1, hk2]; ring
  have hfe_lcl : ∀ a : Fin n, foxExtAxis n (Fin.last n) a.castSucc (Fin.last n) = 0 := fun a => by
    rw [(foxExtAxis_isSym3 n).sym12]; exact hfe_cll a
  have hfe_llc : ∀ a : Fin n, foxExtAxis n (Fin.last n) (Fin.last n) a.castSucc = 0 := fun a => by
    rw [(foxExtAxis_isSym3 n).sym23]; exact hfe_lcl a
  have hfe_lll : foxExtAxis n (Fin.last n) (Fin.last n) (Fin.last n) = (n : ℝ) * r := by
    simp [foxExtAxis, traceShift3, lastBasis_last, kron_self, r]; ring
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b j
    unfold gram linComb3
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ t : Fin (n + 1),
        (c * padZero T₀ b.castSucc (Fin.last n) t + s * foxExtAxis n b.castSucc (Fin.last n) t) *
        (c * padZero T₀ (Fin.last n) t j.castSucc + s * foxExtAxis n (Fin.last n) t j.castSucc) =
        s ^ 2 * r ^ 2 * kron b j := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [padZero_last2, padZero_last1, mul_zero, zero_add, hfe_cll, hfe_llc, mul_zero, add_zero,
        hfe_clc, hfe_lcc]
      simp_rw [show ∀ t : Fin n, s * (-r * kron b t) * (s * (-r * kron t j)) =
        kron b t * (s ^ 2 * r ^ 2 * kron t j) by intro t; ring, sum_kron_mul]
    have hbody : ∑ a : Fin n, ∑ t : Fin (n + 1),
        (c * padZero T₀ b.castSucc a.castSucc t + s * foxExtAxis n b.castSucc a.castSucc t) *
        (c * padZero T₀ a.castSucc t j.castSucc + s * foxExtAxis n a.castSucc t j.castSucc) =
        c ^ 2 * ((1 / (n : ℝ)) * kron b j) + s ^ 2 * r ^ 2 * kron b j := by
      simp_rw [Fin.sum_univ_castSucc, padZero_castSucc, padZero_last3, padZero_last2, mul_zero,
        zero_add, hfe_ccc, mul_zero, add_zero, hfe_ccl, hfe_clc, sum_add_distrib]
      congr 1
      · simp_rw [show ∀ a t : Fin n, c * T₀ b a t * (c * T₀ a t j) = c ^ 2 * (T₀ b a t * T₀ a t j) by
          intros; ring, ← mul_sum]
        rw [← hG b j]; rfl
      · simp_rw [show ∀ a : Fin n, s * (-r * kron b a) * (s * (-r * kron a j)) =
          kron b a * (s ^ 2 * r ^ 2 * kron a j) by intro a; ring, sum_kron_mul]
    rw [hbody, hlast, hr2]
    ring
  · intro b
    unfold gram linComb3
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.sum_univ_castSucc, padZero_castSucc, padZero_last1, padZero_last2, padZero_last3,
      hfe_ccc, hfe_ccl, hfe_clc, hfe_lcc, hfe_cll, hfe_lcl, hfe_llc, hfe_lll,
      mul_zero, zero_mul, add_zero, zero_add]
    have h0 : ∑ a : Fin n, ∑ t : Fin n, c * T₀ b a t * (s * (-r * kron a t)) = 0 := by
      simp_rw [show ∀ a t : Fin n, c * T₀ b a t * (s * (-r * kron a t)) =
        kron a t * (-c * s * r * T₀ b a t) by intros; ring, sum_kron_mul, ← mul_sum]
      have : ∑ a : Fin n, T₀ b a a = 0 :=
        (sum_congr rfl fun a _ => hT₀.cyc b a a).trans (hH b)
      rw [this, mul_zero]
    exact by simpa [sum_const_zero] using h0
  · intro j
    rw [gram_sym (linComb3_isSym3 c (padZero_isSym3 hT₀) s (foxExtAxis_isSym3 n))]
    unfold gram linComb3
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.sum_univ_castSucc, padZero_castSucc, padZero_last1, padZero_last2, padZero_last3,
      hfe_ccc, hfe_ccl, hfe_clc, hfe_lcc, hfe_cll, hfe_lcl, hfe_llc, hfe_lll,
      mul_zero, zero_mul, add_zero, zero_add, sum_const_zero]
    simp_rw [show ∀ a t : Fin n, c * T₀ j a t * (s * (-r * kron a t)) =
      kron a t * (-c * s * r * T₀ j a t) by intros; ring, sum_kron_mul, ← mul_sum]
    have : ∑ a : Fin n, T₀ j a a = 0 :=
      (sum_congr rfl fun a _ => hT₀.cyc j a a).trans (hH j)
    rw [this, mul_zero]
  · unfold gram linComb3
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.sum_univ_castSucc, padZero_castSucc, padZero_last1, padZero_last2, padZero_last3,
      hfe_ccc, hfe_ccl, hfe_clc, hfe_lcc, hfe_cll, hfe_lcl, hfe_llc, hfe_lll,
      mul_zero, zero_mul, add_zero, zero_add, sum_const_zero]
    have h1 : ∑ a : Fin n, ∑ t : Fin n, s * (-r * kron a t) * (s * (-r * kron a t)) =
        (n : ℝ) * s ^ 2 * r ^ 2 := by
      simp_rw [show ∀ a t : Fin n, s * (-r * kron a t) * (s * (-r * kron a t)) =
        s ^ 2 * r ^ 2 * kron a t ^ 2 by intros; ring, ← mul_sum, sum_sum_kron_sq]
      ring
    rw [h1, show s * ((n : ℝ) * r) * (s * ((n : ℝ) * r)) = (n : ℝ) ^ 2 * s ^ 2 * r ^ 2 by ring]
    rw [← add_mul, ← add_mul, hr2]
    field_simp
    ring

theorem fox_conformal_extension_noncritical {n : ℕ} (hn : 3 ≤ n)
    {T₀ : Fin n → Fin n → Fin n → ℝ} (hT₀ : IsSym3 T₀) (hH : IsHarmonic T₀)
    (hG : ∀ b j : Fin n, gram T₀ b j = (1 / (n : ℝ)) * kron b j) :
    let cF : ℝ := Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) - 1)) / ((n : ℝ) + 1)
    let sF : ℝ := Real.sqrt ((n : ℝ) + 3) / ((n : ℝ) + 1)
    let curve : ℝ → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ := fun θ =>
      linComb3 (Real.cos θ * cF - Real.sin θ * sF) (padZero T₀)
               (Real.sin θ * cF + Real.cos θ * sF) (foxExtAxis n)
    IsSym3 (foxExtTensor T₀) ∧
    IsHarmonic (foxExtTensor T₀) ∧
    normSq3 (foxExtTensor T₀) = 1 ∧
    (∀ b j : Fin (n + 1), gram (foxExtTensor T₀) b j = (1 / ((n : ℝ) + 1)) * kron b j) ∧
    (∀ c s : ℝ, normSq4 (weyl (linComb3 c (padZero T₀) s (foxExtAxis n))) =
      c ^ 4 * normSq4 (weyl T₀)) ∧
    curve 0 = foxExtTensor T₀ ∧
    (∀ θ : ℝ, IsSym3 (curve θ) ∧ IsHarmonic (curve θ) ∧ normSq3 (curve θ) = 1) ∧
    (∀ α γ : ℝ,
      HasDerivAt (fun θ => curvEnergy α γ (curve θ))
        (-2 * cF ^ 3 * sF * normSq4 (weyl T₀)) 0) ∧
    (0 < normSq4 (weyl T₀) → -2 * cF ^ 3 * sF * normSq4 (weyl T₀) < 0) := by
  have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn1 : 1 ≤ n := by omega
  have hN : normSq3 T₀ = 1 := by
    rw [← trace_gram hT₀]
    simp_rw [hG, kron_self, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  intro cF sF curve
  have hcF_pos : 0 < cF := div_pos (Real.sqrt_pos.mpr (by nlinarith)) (by linarith)
  have hsF_pos : 0 < sF := div_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
  have hcsF : cF ^ 2 + sF ^ 2 = 1 := by
    simp only [cF, sF, div_pow,
      Real.sq_sqrt (by nlinarith : (0 : ℝ) ≤ (n + 2) * (n - 1)),
      Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n + 3)]
    field_simp
    ring
  have hlc_sym : ∀ c s, IsSym3 (linComb3 c (padZero T₀) s (foxExtAxis n)) := fun c s =>
    linComb3_isSym3 c (padZero_isSym3 hT₀) s (foxExtAxis_isSym3 n)
  have hlc_har : ∀ c s, IsHarmonic (linComb3 c (padZero T₀) s (foxExtAxis n)) := by
    intro c s t; unfold traceVec linComb3
    simp_rw [sum_add_distrib, ← mul_sum]
    change c * traceVec (padZero T₀) t + s * traceVec (foxExtAxis n) t = 0
    rw [padZero_isHarmonic hH t, foxExtAxis_isHarmonic n t, mul_zero, mul_zero, add_zero]
  have hf_gram : ∀ b j : Fin (n + 1),
      gram (foxExtTensor T₀) b j = (1 / ((n : ℝ) + 1)) * kron b j := by
    have hg := gram_linComb_pad_axis hn1 hT₀ hH hG cF sF
    have hdiag : cF ^ 2 / (n : ℝ) + 2 * sF ^ 2 / ((n : ℝ) * ((n : ℝ) + 3)) =
        1 / ((n : ℝ) + 1) := by
      simp only [cF, sF, div_pow,
        Real.sq_sqrt (by nlinarith : (0 : ℝ) ≤ (n + 2) * (n - 1)),
        Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n + 3)]
      field_simp
      ring
    have hlast : sF ^ 2 * ((n : ℝ) + 1) / ((n : ℝ) + 3) = 1 / ((n : ℝ) + 1) := by
      simp only [sF, div_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n + 3)]
      field_simp
    have hft_def : foxExtTensor T₀ = linComb3 cF (padZero T₀) sF (foxExtAxis n) := rfl
    refine Fin.lastCases (Fin.lastCases ?_ fun j => ?_) (fun b => Fin.lastCases ?_ fun j => ?_)
    · rw [hft_def, kron_self, mul_one]; exact hg.2.2.2.trans hlast
    · rw [hft_def, show kron (Fin.last n) j.castSucc = 0 from if_neg (Fin.castSucc_ne_last j).symm, mul_zero]
      exact hg.2.2.1 j
    · rw [hft_def, show kron b.castSucc (Fin.last n) = 0 from if_neg (Fin.castSucc_ne_last b), mul_zero]
      exact hg.2.1 b
    · rw [hft_def, show kron b.castSucc j.castSucc = kron b j by simp [kron]]
      exact (hg.1 b j).trans (by rw [hdiag])
  have hweyl_lc : ∀ c s : ℝ,
      normSq4 (weyl (linComb3 c (padZero T₀) s (foxExtAxis n))) = c ^ 4 * normSq4 (weyl T₀) := by
    intro c s
    set r : ℝ := 1 / Real.sqrt ((n : ℝ) * ((n : ℝ) + 3))
    let Tsum : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ :=
      fun a b d => scale3 c (padZero T₀) a b d
        + (s * r * ((n : ℝ) + 3)) * (lastBasis n a * lastBasis n b * lastBasis n d)
    have hTsum_sym : IsSym3 Tsum :=
      { sym12 := fun a b d => by simp only [Tsum, (scale3_isSym3 c (padZero_isSym3 hT₀)).sym12]; ring
        sym23 := fun a b d => by simp only [Tsum, (scale3_isSym3 c (padZero_isSym3 hT₀)).sym23]; ring }
    have hshift : linComb3 c (padZero T₀) s (foxExtAxis n) =
        conformalShift Tsum (lastBasis n) (-(s * r)) := by
      funext a b d; simp only [linComb3, foxExtAxis, conformalShift, Tsum, scale3, r]; ring
    have hcurv_eq : ∀ a b i j, curv Tsum a b i j = curv (scale3 c (padZero T₀)) a b i j := by
      intro a b i j
      unfold curv Tsum
      refine sum_congr rfl fun t _ => ?_
      have hkill : ∀ p q u v w : Fin (n + 1),
          scale3 c (padZero T₀) p q t * (lastBasis n u * lastBasis n t * lastBasis n v) = 0 := by
        intro p q u v _
        refine Fin.lastCases (by simp [scale3, padZero_last3]) (fun k => by
          simp [lastBasis_castSucc]) t
      have h1 := hkill a i b j t
      have h2 := hkill b t a i t
      have h3 := hkill b i a j t
      have h4 := hkill a t b i t
      have h2' : lastBasis n a * lastBasis n i * lastBasis n t * scale3 c (padZero T₀) b t j = 0 := by
        refine Fin.lastCases (by simp [scale3, padZero_last2]) (fun k => by
          simp [lastBasis_castSucc]) t
      have h4' : lastBasis n b * lastBasis n i * lastBasis n t * scale3 c (padZero T₀) a t j = 0 := by
        refine Fin.lastCases (by simp [scale3, padZero_last2]) (fun k => by
          simp [lastBasis_castSucc]) t
      linear_combination (s * r * ((n : ℝ) + 3)) * h1 + (s * r * ((n : ℝ) + 3)) * h2'
        - (s * r * ((n : ℝ) + 3)) * h3 - (s * r * ((n : ℝ) + 3)) * h4'
    have hweyl_eq : ∀ a b i j, weyl Tsum a b i j = c ^ 2 * weyl (padZero T₀) a b i j := by
      intro a b i j
      rw [← weyl_scale3 c (padZero T₀)]
      unfold weyl knId ricci0 scalarCurv ricci
      simp_rw [hcurv_eq]
    unfold normSq4
    simp_rw [hshift, weyl_conformalShift (by omega : 3 ≤ n + 1) hTsum_sym, hweyl_eq, mul_pow,
      ← mul_sum]
    rw [show (c ^ 2) ^ 2 = c ^ 4 by ring]
    exact congrArg (c ^ 4 * ·) (normSq4_weyl_padZero_einstein hn hT₀ hH hG)
  have hcurv0 : curve 0 = foxExtTensor T₀ := by
    funext a b d; simp [curve, foxExtTensor, linComb3, cF, sF]
  have hcurv_props : ∀ θ : ℝ, IsSym3 (curve θ) ∧ IsHarmonic (curve θ) ∧ normSq3 (curve θ) = 1 := by
    intro θ
    refine ⟨hlc_sym _ _, hlc_har _ _, ?_⟩
    rw [normSq3_linComb_pad_axis hn1 hN]
    have htrig := Real.cos_sq_add_sin_sq θ
    nlinarith
  refine ⟨hlc_sym cF sF, hlc_har cF sF, (normSq3_linComb_pad_axis hn1 hN cF sF).trans hcsF,
    hf_gram, hweyl_lc, hcurv0, hcurv_props, ?_, ?_⟩
  · intro α γ
    let fc : ℝ → ℝ := fun θ => Real.cos θ * cF - Real.sin θ * sF
    let fs : ℝ → ℝ := fun θ => Real.sin θ * cF + Real.cos θ * sF
    have hdfc : HasDerivAt fc (-sF) 0 := by
      have h1 := (Real.hasDerivAt_cos 0).mul_const cF
      have h2 := (Real.hasDerivAt_sin 0).mul_const sF
      simpa [fc] using h1.fun_sub h2
    have hdfs : HasDerivAt fs cF 0 := by
      have h1 := (Real.hasDerivAt_sin 0).mul_const cF
      have h2 := (Real.hasDerivAt_cos 0).mul_const sF
      simpa [fs] using h1.fun_add h2
    have hfc0 : fc 0 = cF := by simp [fc]
    have hfs0 : fs 0 = sF := by simp [fs]
    have hd_weyl : HasDerivAt (fun θ => (1 / 2 : ℝ) * normSq4 (weyl (curve θ)))
        (-2 * cF ^ 3 * sF * normSq4 (weyl T₀)) 0 := by
      simp_rw [show ∀ θ, normSq4 (weyl (curve θ)) = fc θ ^ 4 * normSq4 (weyl T₀) from
        fun θ => hweyl_lc (fc θ) (fs θ)]
      have hp := ((hdfc.pow 4).mul_const (normSq4 (weyl T₀))).const_mul (1 / 2 : ℝ)
      convert hp using 1
      rw [hfc0]; ring
    have hd_ric : HasDerivAt (fun θ => α * normSq2 (ricci0 (curve θ))) 0 0 := by
      have hpair : ∀ b j : Fin (n + 1), HasDerivAt (fun θ => ricci0 (curve θ) b j ^ 2) 0 0 := by
        intro b j
        have hdiff : DifferentiableAt ℝ (fun θ => ricci0 (curve θ) b j) 0 := by
          have hg_diff : ∀ p q : Fin (n + 1), DifferentiableAt ℝ (fun θ => gram (curve θ) p q) 0 := by
            intro p q
            unfold gram curve linComb3
            refine DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun t _ => ?_
            exact (((hdfc.differentiableAt.mul_const _).add
              (hdfs.differentiableAt.mul_const _)).mul
              ((hdfc.differentiableAt.mul_const _).add (hdfs.differentiableAt.mul_const _)))
          have heq : (fun θ => ricci0 (curve θ) b j) =
              fun θ => -gram (curve θ) b j - (-1 / ((n + 1 : ℕ) : ℝ)) * kron b j := by
            funext θ
            have hp := hcurv_props θ
            unfold ricci0
            rw [ricci_eq_neg_gram hp.1 hp.2.1, scalarCurv_eq_neg_normSq3 hp.1 hp.2.1, hp.2.2]
          rw [heq]
          exact (hg_diff b j).neg.sub_const _
        have hzero : ricci0 (curve 0) b j = 0 := by
          have hft_def : foxExtTensor T₀ = linComb3 cF (padZero T₀) sF (foxExtAxis n) := rfl
          rw [hcurv0]
          unfold ricci0
          rw [ricci_eq_neg_gram (hft_def ▸ hlc_sym cF sF) (hft_def ▸ hlc_har cF sF), hf_gram b j,
            scalarCurv_eq_neg_normSq3 (hft_def ▸ hlc_sym cF sF) (hft_def ▸ hlc_har cF sF),
            hft_def, (normSq3_linComb_pad_axis hn1 hN cF sF).trans hcsF, Nat.cast_add, Nat.cast_one]
          ring
        have hp := hdiff.hasDerivAt.pow 2
        convert hp using 1
        rw [hzero]; ring
      unfold normSq2
      have hsum : HasDerivAt (fun θ => ∑ b : Fin (n + 1), ∑ j : Fin (n + 1),
          ricci0 (curve θ) b j ^ 2) 0 0 := by
        simpa using HasDerivAt.fun_sum fun b (_ : b ∈ univ) =>
          HasDerivAt.fun_sum fun j (_ : j ∈ univ) => hpair b j
      simpa using hsum.const_mul α
    have hd_scal : HasDerivAt
        (fun θ => γ * (normSq1 (traceVec (curve θ)) - normSq3 (curve θ)) ^ 2) 0 0 := by
      have hconst : (fun θ => γ * (normSq1 (traceVec (curve θ)) - normSq3 (curve θ)) ^ 2) =
          fun _ => γ := by
        funext θ
        have hp := hcurv_props θ
        have ht0 : normSq1 (traceVec (curve θ)) = 0 :=
          sum_eq_zero fun t _ => by rw [hp.2.1 t]; simp
        rw [ht0, hp.2.2]; ring
      rw [hconst]
      exact hasDerivAt_const 0 γ
    unfold curvEnergy
    simpa using (hd_weyl.fun_add hd_ric).fun_add hd_scal
  · intro hwpos
    nlinarith [pow_pos hcF_pos 3, mul_pos (pow_pos hcF_pos 3) hsF_pos]

end HarmonicCubic
