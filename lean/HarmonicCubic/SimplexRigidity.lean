import HarmonicCubic.WeylIdentity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Regular `m`-Simplex Attainment, Flat `(m+1)`-D Lift, and Complete Rigidity

Proves four main results for every integer `m ≥ 2`:

1. **Regular simplex attainment (`simplexTensor_attains_bound`):** Using the explicit
   Householder reflection in `ℝ^{m+1}` taking `e₀` to `(1 / √(m + 1)) • 1`, constructs
   `m + 1` unit vertices `simplexVertex m : Fin (m + 1) → Fin m → ℝ` forming a centered
   regular `m`-simplex (`∑ r, v r a = 0`, `‖v r‖² = 1`, `⟨v r, v s⟩ = -1 / m` for `r ≠ s`)
   whose cubic tensor `simplexTensor m` is symmetric, harmonic, nonzero (`‖T‖_F² = m(m-1)/(m+1)`),
   and achieves `commEnergy T = (1 / (m * (m - 1))) * ‖T‖_F⁴`.
2. **Flat Euclidean ODECO lift (`liftTensor_comm_zero`):** Any normalized harmonic minimizer
   `T` on `ℝ^m` (with `‖T‖_F² = m * (m - 1)`) extends to a totally symmetric 3-tensor
   `liftTensor T` on `ℝ^{m+1}` (with `0`-slice equal to `I_{m+1}`) whose multiplication
   matrices pairwise commute (`curv (liftTensor T) = 0`).
3. **Complete rigidity (`harmonic_equality_is_regular_simplex`):** Simultaneously
   diagonalizing the lifted commuting symmetric matrices via the spectral theorem proves that
   *every* nonzero harmonic symmetric 3-tensor `T` on `ℝ^m` attaining
   `commEnergy T = (1 / (m * (m - 1))) * ‖T‖_F⁴` equals a positive multiple of
   `∑ r : Fin (m + 1), v r a * v r b * v r c` for a centered unit regular `m`-simplex `v`.
4. **Lorentzian constant-curvature twin (`lorentzianTensor_attains_scalar_gap`):** On the
   opposite sign sector `‖h(T)‖² > ‖T‖_F²`, `T = 2 x₀³ + 3 x₀ ∑_{i ≥ 1} x_i²` attains
   `commEnergy T = (1 / (m * (m - 1))) * (‖T‖_F² - ‖h(T)‖²)²` with `curv T = +constCurv`.
-/

namespace HarmonicCubic

open Finset Matrix

/-! ### 1. Explicit Householder regular `m`-simplex attainment -/

/-- Householder orthogonal matrix `H` on `Fin (m + 1)` with first row identically `1 / √(m + 1)`. -/
noncomputable def simplexHouseholder (m : ℕ) (i j : Fin (m + 1)) : ℝ :=
  let s := Real.sqrt ((m : ℝ) + 1)
  let w : Fin (m + 1) → ℝ := fun k => if k = 0 then s - 1 else -1
  kron i j - w i * w j / (s * (s - 1))

theorem simplexHouseholder_sym (m : ℕ) (i j : Fin (m + 1)) :
    simplexHouseholder m i j = simplexHouseholder m j i := by
  unfold simplexHouseholder
  dsimp only
  rw [kron_sym, mul_comm]

theorem simplexHouseholder_zero_row {m : ℕ} (hm : 1 ≤ m) (r : Fin (m + 1)) :
    simplexHouseholder m 0 r = 1 / Real.sqrt ((m : ℝ) + 1) := by
  have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hs1 : 1 < Real.sqrt ((m : ℝ) + 1) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  have hs0 : Real.sqrt ((m : ℝ) + 1) ≠ 0 := by linarith
  have hsm : Real.sqrt ((m : ℝ) + 1) - 1 ≠ 0 := by linarith
  unfold simplexHouseholder
  by_cases hr : r = 0
  · subst hr; simp only [kron_self, ↓reduceIte]; field_simp; ring
  · simp only [kron, hr, Ne.symm hr, ↓reduceIte]; field_simp; ring

theorem simplexHouseholder_orth {m : ℕ} (hm : 1 ≤ m) (i j : Fin (m + 1)) :
    ∑ r : Fin (m + 1), simplexHouseholder m i r * simplexHouseholder m j r = kron i j := by
  have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set s := Real.sqrt ((m : ℝ) + 1)
  have hs_sq : s ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hs1 : 1 < s := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hs0 : s ≠ 0 := by linarith
  have hsm : s - 1 ≠ 0 := by linarith
  let w : Fin (m + 1) → ℝ := fun k => if k = 0 then s - 1 else -1
  have hw2 : ∑ r : Fin (m + 1), w r ^ 2 = 2 * s * (s - 1) := by
    rw [Fin.sum_univ_succ]
    simp only [w, ↓reduceIte, Fin.succ_ne_zero, neg_sq, one_pow, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    nlinarith [hs_sq]
  have hpt : ∀ r : Fin (m + 1),
      simplexHouseholder m i r * simplexHouseholder m j r =
        kron i r * kron j r
          - (w j / (s * (s - 1))) * (kron i r * w r)
          - (w i / (s * (s - 1))) * (kron j r * w r)
          + (w i * w j / (s * (s - 1)) ^ 2) * w r ^ 2 := by
    intro r
    change (kron i r - w i * w r / (s * (s - 1))) * (kron j r - w j * w r / (s * (s - 1))) = _
    field_simp [hs0, hsm]
    ring
  simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_kron_mul, kron_sym j i, hw2]
  field_simp [hs0, hsm]
  ring

/-- Centered unit vertices of the regular `m`-simplex in `ℝ^m`. -/
noncomputable def simplexVertex (m : ℕ) (r : Fin (m + 1)) (a : Fin m) : ℝ :=
  Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * simplexHouseholder m a.succ r

/-- A predicate certifying that `v : Fin (m + 1) → Fin m → ℝ` forms a centered unit regular `m`-simplex. -/
def IsRegularSimplex {m : ℕ} (v : Fin (m + 1) → Fin m → ℝ) : Prop :=
  (∀ a : Fin m, ∑ r : Fin (m + 1), v r a = 0) ∧
  (∀ r : Fin (m + 1), ∑ a : Fin m, v r a ^ 2 = 1) ∧
  (∀ r s : Fin (m + 1), r ≠ s → ∑ a : Fin m, v r a * v s a = -(1 : ℝ) / (m : ℝ))

theorem simplexVertex_isRegular {m : ℕ} (hm : 1 ≤ m) :
    IsRegularSimplex (simplexVertex m) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  set s := Real.sqrt ((m : ℝ) + 1)
  have hs_sq : s ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (le_of_lt hm1_pos)
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm1_pos)
  set c := Real.sqrt (((m : ℝ) + 1) / (m : ℝ))
  have hc_sq : c ^ 2 = ((m : ℝ) + 1) / (m : ℝ) := Real.sq_sqrt (div_nonneg (le_of_lt hm1_pos) (le_of_lt hm_pos))
  refine ⟨?_, ?_, ?_⟩
  · intro a
    unfold simplexVertex
    rw [← mul_sum]
    have h0 := simplexHouseholder_orth hm 0 a.succ
    simp only [kron, (Fin.succ_ne_zero a).symm, ↓reduceIte] at h0
    simp_rw [simplexHouseholder_zero_row hm, ← mul_sum] at h0
    have hsum : ∑ r : Fin (m + 1), simplexHouseholder m a.succ r = 0 := by
      have hne : (1 : ℝ) / s ≠ 0 := one_div_ne_zero hs_ne
      exact (mul_eq_zero.mp h0).resolve_left hne
    rw [hsum, mul_zero]
  · intro r
    unfold simplexVertex
    have hcol := simplexHouseholder_orth hm r r
    simp_rw [simplexHouseholder_sym m r] at hcol
    rw [Fin.sum_univ_succ, simplexHouseholder_zero_row hm r, kron_self] at hcol
    have hrest : ∑ a : Fin m, simplexHouseholder m a.succ r ^ 2 = (m : ℝ) / ((m : ℝ) + 1) := by
      simp_rw [← sq] at hcol
      have hinv : (1 / s) ^ 2 = 1 / ((m : ℝ) + 1) := by rw [div_pow, one_pow, hs_sq]
      rw [hinv] at hcol
      field_simp at hcol ⊢
      linarith
    change ∑ a : Fin m, (c * simplexHouseholder m a.succ r) ^ 2 = 1
    simp_rw [mul_pow, ← mul_sum, hrest, hc_sq]
    field_simp
  · intro r s' hrs
    unfold simplexVertex
    have hcol := simplexHouseholder_orth hm r s'
    simp_rw [simplexHouseholder_sym m r, simplexHouseholder_sym m s'] at hcol
    rw [Fin.sum_univ_succ, simplexHouseholder_zero_row hm r, simplexHouseholder_zero_row hm s'] at hcol
    simp only [kron, hrs, ↓reduceIte] at hcol
    have hrest : ∑ a : Fin m, simplexHouseholder m a.succ r * simplexHouseholder m a.succ s' =
        -(1 : ℝ) / ((m : ℝ) + 1) := by
      have hinv : 1 / Real.sqrt ((m : ℝ) + 1) * (1 / Real.sqrt ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
        rw [← sq, div_pow, one_pow, Real.sq_sqrt (le_of_lt hm1_pos)]
      rw [hinv] at hcol
      rw [neg_div]
      linarith
    change ∑ a : Fin m, (c * simplexHouseholder m a.succ r) * (c * simplexHouseholder m a.succ s') = _
    simp_rw [show ∀ a : Fin m, c * simplexHouseholder m a.succ r * (c * simplexHouseholder m a.succ s') =
      c ^ 2 * (simplexHouseholder m a.succ r * simplexHouseholder m a.succ s') by intro a; ring,
      ← mul_sum, hrest, hc_sq]
    field_simp

/-- Cubic tensor generated by a finite family of `m + 1` vectors `v r ∈ ℝ^m`. -/
def simplexCubic {m : ℕ} (v : Fin (m + 1) → Fin m → ℝ) (a b c : Fin m) : ℝ :=
  ∑ r : Fin (m + 1), v r a * v r b * v r c

theorem simplexCubic_isSym3 {m : ℕ} (v : Fin (m + 1) → Fin m → ℝ) : IsSym3 (simplexCubic v) where
  sym12 a b c := sum_congr rfl fun _ _ => by ring
  sym23 a b c := sum_congr rfl fun _ _ => by ring

theorem simplexCubic_isHarmonic {m : ℕ} {v : Fin (m + 1) → Fin m → ℝ}
    (hv : IsRegularSimplex v) : IsHarmonic (simplexCubic v) := by
  intro t
  unfold traceVec simplexCubic
  rw [sum_comm]
  simp_rw [show ∀ r a, v r a * v r a * v r t = v r a ^ 2 * v r t by intros; ring, ← sum_mul,
    hv.2.1, one_mul]
  exact hv.1 t

/-- Row orthogonality for any centered unit regular `m`-simplex: `∑ r, v r a * v r b = ((m + 1) / m) δ_{ab}`. -/
private theorem regularSimplex_row_orth {m : ℕ} (hm : 1 ≤ m) {v : Fin (m + 1) → Fin m → ℝ}
    (hv : IsRegularSimplex v) (a b : Fin m) :
    ∑ r : Fin (m + 1), v r a * v r b = (((m : ℝ) + 1) / (m : ℝ)) * kron a b := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  set α := Real.sqrt ((m : ℝ) / ((m : ℝ) + 1))
  have hα_sq : α ^ 2 = (m : ℝ) / ((m : ℝ) + 1) := Real.sq_sqrt (by positivity)
  set s := Real.sqrt ((m : ℝ) + 1)
  have hs_sq : s ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (le_of_lt hm1_pos)
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i r =>
    Fin.cases (1 / s) (fun a => α * v r a) i
  have hUtU : Uᵀ * U = 1 := by
    ext r q
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [U, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      Matrix.one_apply]
    by_cases hrq : r = q
    · subst hrq
      simp only [↓reduceIte]
      have h1 : 1 / s * (1 / s) = 1 / ((m : ℝ) + 1) := by rw [← sq, div_pow, one_pow, hs_sq]
      simp_rw [show ∀ i : Fin m, α * v r i * (α * v r i) = α ^ 2 * v r i ^ 2 by intros; ring,
        ← mul_sum, hv.2.1 r, mul_one, h1, hα_sq]
      field_simp
      ring
    · simp only [hrq, ↓reduceIte]
      have h1 : 1 / s * (1 / s) = 1 / ((m : ℝ) + 1) := by rw [← sq, div_pow, one_pow, hs_sq]
      simp_rw [show ∀ i : Fin m, α * v r i * (α * v q i) = α ^ 2 * (v r i * v q i) by intros; ring,
        ← mul_sum, hv.2.2 r q hrq, h1, hα_sq]
      field_simp
      ring
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hab := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => M a.succ b.succ) hUUt
  rw [Matrix.mul_apply] at hab
  simp only [U, Matrix.transpose_apply, Matrix.of_apply, Fin.cases_succ, Matrix.one_apply,
    Fin.succ_inj] at hab
  simp_rw [show ∀ r, α * v r a * (α * v r b) = α ^ 2 * (v r a * v r b) by intros; ring,
    ← mul_sum, hα_sq] at hab
  change ((m : ℝ) / ((m : ℝ) + 1)) * ∑ r, v r a * v r b = kron a b at hab
  have := congrArg (fun x => (((m : ℝ) + 1) / (m : ℝ)) * x) hab
  rw [← mul_assoc] at this
  have hcancel : ((m : ℝ) + 1) / (m : ℝ) * ((m : ℝ) / ((m : ℝ) + 1)) = 1 := by field_simp
  rwa [hcancel, one_mul] at this

theorem simplexCubic_normSq3 {m : ℕ} (hm : 1 ≤ m) {v : Fin (m + 1) → Fin m → ℝ}
    (hv : IsRegularSimplex v) :
    normSq3 (simplexCubic v) = ((m : ℝ) - 1) * ((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdot : ∀ r s : Fin (m + 1), ∑ a : Fin m, v r a * v s a =
      (((m : ℝ) + 1) / (m : ℝ)) * kron r s - 1 / (m : ℝ) := by
    intro r s
    by_cases hrs : r = s
    · subst hrs; simp only [kron_self, mul_one, ← sq, hv.2.1]; field_simp; ring
    · simp only [kron, hrs, ↓reduceIte, mul_zero, zero_sub, hv.2.2 r s hrs]; ring
  have hrow := regularSimplex_row_orth hm hv
  unfold normSq3 simplexCubic
  simp_rw [sq, sum_mul, mul_sum]
  have hrw :
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
        v r a * v r b * v r c * (v s a * v s b * v s c) =
      ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
        (∑ a : Fin m, v r a * v s a) ^ 3 := by
    calc
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
          v r a * v r b * v r c * (v s a * v s b * v s c)
          = ∑ a : Fin m, ∑ b : Fin m, ∑ r : Fin (m + 1), ∑ s : Fin (m + 1), ∑ c : Fin m,
              (v r a * v s a) * (v r b * v s b) * (v r c * v s c) := by
            refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
            rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
            rw [sum_comm]; exact sum_congr rfl fun s _ => sum_congr rfl fun c _ => by ring
      _ = ∑ a : Fin m, ∑ r : Fin (m + 1), ∑ s : Fin (m + 1), ∑ b : Fin m,
            (v r a * v s a) * (v r b * v s b) * (∑ c : Fin m, v r c * v s c) := by
            refine sum_congr rfl fun a _ => ?_
            simp_rw [← mul_sum]
            rw [sum_comm]; exact sum_congr rfl fun r _ => sum_comm
      _ = ∑ a : Fin m, ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
            (v r a * v s a) * (∑ b : Fin m, v r b * v s b) * (∑ c : Fin m, v r c * v s c) := by
            refine sum_congr rfl fun a _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
            rw [← sum_mul, ← mul_sum]
      _ = ∑ r : Fin (m + 1), ∑ s : Fin (m + 1), ∑ a : Fin m,
            (v r a * v s a) * (∑ b : Fin m, v r b * v s b) * (∑ c : Fin m, v r c * v s c) := by
            rw [sum_comm]; exact sum_congr rfl fun r _ => sum_comm
      _ = ∑ r : Fin (m + 1), ∑ s : Fin (m + 1), (∑ a : Fin m, v r a * v s a) ^ 3 := by
            refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
            rw [← sum_mul, ← sum_mul]; ring
  rw [hrw]
  simp_rw [hdot]
  have hinner : ∀ r : Fin (m + 1),
      ∑ s : Fin (m + 1), ((((m : ℝ) + 1) / (m : ℝ)) * kron r s - 1 / (m : ℝ)) ^ 3 =
        1 - 1 / (m : ℝ) ^ 2 := by
    intro r
    rw [← add_sum_erase _ _ (mem_univ r)]
    simp only [kron_self, mul_one]
    have h1 : (((m : ℝ) + 1) / (m : ℝ) - 1 / (m : ℝ)) ^ 3 = 1 := by field_simp; ring
    have h2 : ∑ s ∈ univ.erase r, ((((m : ℝ) + 1) / (m : ℝ)) * kron r s - 1 / (m : ℝ)) ^ 3 =
        (m : ℝ) * (-(1 / (m : ℝ))) ^ 3 := by
      have : ∀ s ∈ univ.erase r,
          ((((m : ℝ) + 1) / (m : ℝ)) * kron r s - 1 / (m : ℝ)) ^ 3 = (-(1 / (m : ℝ))) ^ 3 := by
        intro s hs
        simp [kron, (mem_erase.mp hs).1.symm]
      rw [sum_congr rfl this, sum_const, card_erase_of_mem (mem_univ r), card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [h1, h2]
    field_simp
    ring
  simp_rw [hinner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem simplexCubic_curv {m : ℕ} (hm : 1 ≤ m) {v : Fin (m + 1) → Fin m → ℝ}
    (hv : IsRegularSimplex v) (a b i j : Fin m) :
    curv (simplexCubic v) a b i j =
      -(((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 3) * constCurv a b i j := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod : ∀ x y p q : Fin m,
      ∑ t : Fin m, simplexCubic v x p t * simplexCubic v y t q =
        (((m : ℝ) + 1) / (m : ℝ)) * (∑ r : Fin (m + 1), v r x * v r p * v r y * v r q)
          - (((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 3) * (kron x p * kron y q) := by
    intro x y p q
    unfold simplexCubic
    have hdot : ∀ r s : Fin (m + 1), ∑ t : Fin m, v r t * v s t =
        (((m : ℝ) + 1) / (m : ℝ)) * kron r s - 1 / (m : ℝ) := by
      intro r s
      by_cases hrs : r = s
      · subst hrs; simp only [kron_self, mul_one, ← sq, hv.2.1]; field_simp; ring
      · simp only [kron, hrs, ↓reduceIte, mul_zero, zero_sub, hv.2.2 r s hrs]; ring
    simp_rw [sum_mul, mul_sum]
    have hre :
        ∑ t : Fin m, ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
          v r x * v r p * v r t * (v s y * v s t * v s q) =
        ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
          (v r x * v r p * v s y * v s q) * (∑ t : Fin m, v r t * v s t) := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by ring
    rw [hre]
    simp_rw [hdot, mul_sub, sum_sub_distrib]
    have ht1 : ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
        v r x * v r p * v s y * v s q * ((((m : ℝ) + 1) / (m : ℝ)) * kron r s) =
        (((m : ℝ) + 1) / (m : ℝ)) * ∑ r : Fin (m + 1), v r x * v r p * v r y * v r q := by
      simp_rw [show ∀ r s, v r x * v r p * v s y * v s q * ((((m : ℝ) + 1) / (m : ℝ)) * kron r s) =
        kron r s * ((((m : ℝ) + 1) / (m : ℝ)) * (v r x * v r p * v s y * v s q)) by intros; ring,
        sum_kron_mul, ← mul_sum]
    have ht2 : ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
        v r x * v r p * v s y * v s q * (1 / (m : ℝ)) =
        (((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 3) * (kron x p * kron y q) := by
      calc
        ∑ r : Fin (m + 1), ∑ s : Fin (m + 1), v r x * v r p * v s y * v s q * (1 / (m : ℝ))
            = (1 / (m : ℝ)) * ((∑ r : Fin (m + 1), v r x * v r p) * (∑ s : Fin (m + 1), v s y * v s q)) := by
              rw [sum_mul, mul_sum]
              refine sum_congr rfl fun r _ => ?_
              rw [mul_sum, mul_sum]
              exact sum_congr rfl fun s _ => by ring
        _ = (((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 3) * (kron x p * kron y q) := by
              rw [regularSimplex_row_orth hm hv x p, regularSimplex_row_orth hm hv y q]
              ring
    rw [ht1, ht2, mul_sum]
  unfold curv
  rw [sum_sub_distrib, hprod a b i j, hprod b a i j]
  have hsym : ∑ r : Fin (m + 1), v r a * v r i * v r b * v r j =
      ∑ r : Fin (m + 1), v r b * v r i * v r a * v r j :=
    sum_congr rfl fun _ _ => by ring
  rw [hsym]
  unfold constCurv
  rw [kron_sym b i, kron_sym a j]
  ring

/-- **Attainment:** Every regular `m`-simplex cubic tensor attains the sharp harmonic floor
`commEnergy T = (1 / (m * (m - 1))) * ‖T‖_F⁴` with `‖T‖_F² > 0` (`m ≥ 2`). -/
theorem simplexCubic_attains_bound {m : ℕ} (hm : 2 ≤ m) {v : Fin (m + 1) → Fin m → ℝ}
    (hv : IsRegularSimplex v) :
    0 < normSq3 (simplexCubic v) ∧
    commEnergy (simplexCubic v) =
      (1 / ((m : ℝ) * ((m : ℝ) - 1))) * normSq3 (simplexCubic v) ^ 2 := by
  have hm1 : 1 ≤ m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [harmonic_commEnergy_eq_iff hm (simplexCubic_isSym3 v) (simplexCubic_isHarmonic hv),
    simplexCubic_normSq3 hm1 hv]
  constructor
  · have hm0 : (0 : ℝ) < m := by linarith
    have hm1' : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    positivity
  · intro a b i j
    rw [simplexCubic_curv hm1 hv a b i j]
    congr 1
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hm1' : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp

/-! ### 2. Flat Euclidean ODECO lift into `ℝ^{m + 1}` -/

/-- Lift a symmetric 3-tensor `T` on `ℝ^m` to `ℝ^{m + 1}` by setting `T̃_{0, α, β} = δ_{α, β}`. -/
def liftTensor {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (α β γ : Fin (m + 1)) : ℝ :=
  Fin.cases (kron β γ)
    (fun a => Fin.cases (kron a.succ γ)
      (fun b => Fin.cases (kron a.succ b.succ)
        (fun c => T a b c) γ) β) α

theorem liftTensor_zero {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (β γ : Fin (m + 1)) :
    liftTensor T 0 β γ = kron β γ := rfl

theorem liftTensor_succ {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (a b c : Fin m) :
    liftTensor T a.succ b.succ c.succ = T a b c := rfl

theorem liftTensor_isSym3 {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T) :
    IsSym3 (liftTensor T) where
  sym12 α β γ := by
    refine Fin.cases ?_ (fun a => ?_) α <;> refine Fin.cases ?_ (fun b => ?_) β <;>
      refine Fin.cases ?_ (fun c => ?_) γ <;> simp [liftTensor, kron, eq_comm]
    simpa using hT.sym12 a b c
  sym23 α β γ := by
    refine Fin.cases ?_ (fun a => ?_) α <;> refine Fin.cases ?_ (fun b => ?_) β <;>
      refine Fin.cases ?_ (fun c => ?_) γ <;> simp [liftTensor, kron, eq_comm]
    simpa using hT.sym23 a b c

theorem liftTensor_traceVec_zero {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) :
    traceVec (liftTensor T) 0 = (m : ℝ) + 1 := by
  unfold traceVec
  rw [Fin.sum_univ_succ]
  simp [liftTensor, kron]
  ring

theorem liftTensor_traceVec_succ {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ}
    (hH : IsHarmonic T) (a : Fin m) :
    traceVec (liftTensor T) a.succ = 0 := by
  unfold traceVec
  rw [Fin.sum_univ_succ]
  simpa [traceVec, liftTensor, kron, (Fin.succ_ne_zero a).symm] using hH a

/-- **Flat Euclidean lift:** Whenever `curv T = -constCurv`, the lifted `(m + 1)`-dimensional
symmetric 3-tensor `liftTensor T` has strictly **zero** curvature (all `m + 1` multiplication
matrices pairwise commute). -/
theorem liftTensor_comm_zero {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsSym3 T) (hconst : ∀ a b i j : Fin m, curv T a b i j = -constCurv a b i j)
    (α β γ δ : Fin (m + 1)) :
    curv (liftTensor T) α β γ δ = 0 := by
  have hL := liftTensor_isSym3 hT
  have hzero_left : ∀ x y z : Fin (m + 1), curv (liftTensor T) 0 x y z = 0 := by
    intro x y z
    unfold curv
    simp_rw [liftTensor_zero, sum_sub_distrib, sum_kron_mul]
    simp_rw [show ∀ t, liftTensor T x y t * kron t z = kron z t * liftTensor T x y t by
      intro t; rw [kron_sym, mul_comm], sum_kron_mul]
    ring
  refine Fin.cases (hzero_left β γ δ) (fun a => ?_) α
  refine Fin.cases (by rw [curv_skew_left, hzero_left, neg_zero]) (fun b => ?_) β
  refine Fin.cases ?_ (fun i => ?_) γ
  · refine Fin.cases ?_ (fun j => ?_) δ
    · unfold curv; rw [Fin.sum_univ_succ]; simp [liftTensor, kron, eq_comm]
    · unfold curv; rw [Fin.sum_univ_succ]
      simp [liftTensor, kron, hT.sym12 b a j]
  · refine Fin.cases ?_ (fun j => ?_) δ
    · unfold curv; rw [Fin.sum_univ_succ]
      simp [liftTensor, kron, hT.sym13 a i b]
    · unfold curv; rw [Fin.sum_univ_succ]
      have hbody : ∑ t : Fin m,
          (T a i t * T b t j - T b i t * T a t j) = curv T a b i j := rfl
      simp only [liftTensor, Fin.cases_zero, Fin.cases_succ, hbody, hconst a b i j, constCurv,
        kron, Fin.succ_inj]
      split_ifs <;> ring

/-! ### 3. Simultaneous orthogonal diagonalization and complete simplex rigidity -/

private theorem exists_common_eigenvector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} (F : ι → Module.End ℝ E)
    (hsym : ∀ i, (F i).IsSymmetric)
    (hcomm : ∀ i j, F i * F j = F j * F i) :
    ∀ n : ℕ, ∀ W : Submodule ℝ E, Module.finrank ℝ W = n → 0 < n →
      (∀ i, ∀ w ∈ W, F i w ∈ W) →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ i, ∃ μ : ℝ, F i v = μ • v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hdim hpos hinv
    by_cases hall : ∀ i, ∃ μ : ℝ, ∀ w ∈ W, F i w = μ • w
    · have hne : (W : Set E) ≠ {0} := by
        intro h0
        have : W = ⊥ := SetLike.ext' h0
        rw [this, finrank_bot] at hdim
        omega
      have ⟨v, hvW, hv0⟩ : ∃ v ∈ W, v ≠ 0 := by
        by_contra h
        push Not at h
        apply hne
        ext x
        simp only [SetLike.mem_coe, Set.mem_singleton_iff]
        exact ⟨h x, fun hx => hx ▸ W.zero_mem⟩
      exact ⟨v, hvW, hv0, fun i => let ⟨μ, hμ⟩ := hall i; ⟨μ, hμ v hvW⟩⟩
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      let f₀ : Module.End ℝ W := (F i₀).restrict (hinv i₀)
      have hf₀_sym : f₀.IsSymmetric := (hsym i₀).restrict_invariant (hinv i₀)
      let b := hf₀_sym.eigenvectorBasis hdim
      let idx0 : Fin n := ⟨0, hpos⟩
      let μ₀ : ℝ := hf₀_sym.eigenvalues hdim idx0
      have hv_eig : f₀ (b idx0) = μ₀ • b idx0 := hf₀_sym.apply_eigenvectorBasis hdim idx0
      let W' : Submodule ℝ E := Module.End.eigenspace (F i₀) μ₀ ⊓ W
      have hmem' : (b idx0 : E) ∈ W' := by
        refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, (b idx0).2⟩
        exact congrArg Subtype.val hv_eig
      have hne' : (b idx0 : E) ≠ 0 := by
        intro h
        exact b.toBasis.ne_zero idx0 (Subtype.ext h)
      have hpos' : 0 < Module.finrank ℝ W' := Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨(b idx0 : E), hmem'⟩, fun h => hne' (congrArg Subtype.val h)⟩
      have hlt' : Module.finrank ℝ W' < n := by
        rw [← hdim]
        apply Submodule.finrank_lt_finrank_of_lt
        refine lt_of_le_of_ne inf_le_right fun heq => ?_
        obtain ⟨w, hw, hne_w⟩ := hi₀ μ₀
        have : w ∈ W' := heq ▸ hw
        exact hne_w (Module.End.mem_eigenspace_iff.mp this.1)
      have hinv' : ∀ j, ∀ w ∈ W', F j w ∈ W' := by
        intro j w ⟨hw1, hw2⟩
        refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hinv j w hw2⟩
        have hc : F i₀ (F j w) = F j (F i₀ w) := LinearMap.congr_fun (hcomm i₀ j) w
        rw [hc, Module.End.mem_eigenspace_iff.mp hw1, map_smul]
      obtain ⟨v, hvW', hv0, hveig⟩ := ih (Module.finrank ℝ W') hlt' W' rfl hpos' hinv'
      exact ⟨v, hvW'.2, hv0, hveig⟩

private theorem exists_joint_orthonormal_eigenbasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} (F : ι → Module.End ℝ E)
    (hsym : ∀ i, (F i).IsSymmetric)
    (hcomm : ∀ i j, F i * F j = F j * F i) :
    ∀ n : ℕ, Module.finrank ℝ E = n →
      ∃ (u : Fin n → E) (lam : ι → Fin n → ℝ),
        (∀ r, ‖u r‖ = 1) ∧
        (∀ r s, r ≠ s → inner ℝ (u r) (u s) = 0) ∧
        (∀ i r, F i (u r) = lam i r • u r) := by
  intro n
  induction n generalizing E with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun _ => Fin.elim0, fun r => r.elim0, fun r => r.elim0, fun _ r => r.elim0⟩
  | succ k ih =>
    intro hdim
    obtain ⟨v, _, hv0, hveig⟩ := exists_common_eigenvector F hsym hcomm (k + 1) ⊤
      (by simpa using hdim) (Nat.succ_pos k) (fun _ _ _ => trivial)
    let u0 : E := ‖v‖⁻¹ • v
    have hu0_norm : ‖u0‖ = 1 := by
      simp [u0, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hu0_eig : ∀ i, ∃ μ : ℝ, F i u0 = μ • u0 := fun i =>
      let ⟨μ, hμ⟩ := hveig i
      ⟨μ, by dsimp only [u0]; rw [map_smul, hμ, smul_comm]⟩
    choose lam0 hlam0 using hu0_eig
    let L : Submodule ℝ E := ℝ ∙ u0
    let W : Submodule ℝ E := Lᗮ
    have hinvW : ∀ i, ∀ w ∈ W, F i w ∈ W := by
      intro i w hw
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw ⊢
      rw [hsym i w u0, hlam0 i, inner_smul_right, hw, mul_zero]
    have hLdim : Module.finrank ℝ L = 1 := finrank_span_singleton (by
      intro h; rw [h, norm_zero] at hu0_norm; norm_num at hu0_norm)
    have hWdim : Module.finrank ℝ W = k := by
      have h1 := Submodule.finrank_add_finrank_orthogonal L
      have h2 : Module.finrank ℝ W = Module.finrank ℝ ↥Lᗮ := rfl
      omega
    let FW : ι → Module.End ℝ W := fun i => (F i).restrict (hinvW i)
    have hWsym : ∀ i, (FW i).IsSymmetric := fun i => (hsym i).restrict_invariant (hinvW i)
    have hWcomm : ∀ i j, FW i * FW j = FW j * FW i := fun i j => by
      ext w
      exact congrArg (fun x => x) (LinearMap.congr_fun (hcomm i j) (w : E))
    obtain ⟨uW, lamW, huW_n, huW_o, huW_e⟩ := ih FW hWsym hWcomm hWdim
    refine ⟨Fin.cons u0 (fun r => (uW r : E)), fun i => Fin.cons (lam0 i) (lamW i), ?_, ?_, ?_⟩
    · refine Fin.cases hu0_norm (fun r => huW_n r)
    · refine Fin.cases ?_ (fun r => ?_)
      · refine Fin.cases (fun h => (h rfl).elim) (fun s _ => ?_)
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (uW s).2
      · refine Fin.cases (fun _ => ?_) (fun s hrs => huW_o r s fun h => hrs (congrArg Fin.succ h))
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (uW r).2
    · intro i
      refine Fin.cases (hlam0 i) (fun r => congrArg Subtype.val (huW_e i r))

/-- **Normalized simplex rigidity:** If `T` is a harmonic symmetric 3-tensor on `ℝ^m` (`m ≥ 2`)
with `‖T‖_F² = m * (m - 1)` attaining `commEnergy T = m * (m - 1)`, then there exists a centered
unit regular `m`-simplex `v` such that `T = (m^(3/2) / (m + 1)) • simplexCubic v`. -/
theorem harmonic_equality_is_regular_simplex_unit {m : ℕ} (hm : 2 ≤ m)
    {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T) (hH : IsHarmonic T)
    (hnorm : normSq3 T = (m : ℝ) * ((m : ℝ) - 1))
    (heq : commEnergy T = (m : ℝ) * ((m : ℝ) - 1)) :
    ∃ v : Fin (m + 1) → Fin m → ℝ, IsRegularSimplex v ∧
      ∀ a b c : Fin m,
        T a b c = ((m : ℝ) * Real.sqrt m / ((m : ℝ) + 1)) * simplexCubic v a b c := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmp1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have heq' : commEnergy T = (1 / ((m : ℝ) * ((m : ℝ) - 1))) * normSq3 T ^ 2 := by
    rw [heq, hnorm]; field_simp
  have hconst : ∀ a b i j : Fin m, curv T a b i j = -constCurv a b i j := by
    intro a b i j
    have h := (harmonic_commEnergy_eq_iff hm hT hH).mp heq' a b i j
    rw [hnorm, div_self (by nlinarith)] at h
    simpa using h
  let S := liftTensor T
  have hS_sym : IsSym3 S := liftTensor_isSym3 hT
  have hS_comm : ∀ α β γ δ : Fin (m + 1), curv S α β γ δ = 0 := liftTensor_comm_zero hT hconst
  let n := m + 1
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let M : Fin n → Module.End ℝ (EuclideanSpace ℝ (Fin n)) := fun α =>
    e.symm.toLinearMap ∘ₗ Matrix.toLin' (Matrix.of fun β γ => S α β γ) ∘ₗ e.toLinearMap
  have hM_apply : ∀ α (x : EuclideanSpace ℝ (Fin n)) β, (M α x).ofLp β = ∑ γ : Fin n, S α β γ * x.ofLp γ := by
    intro α x β
    simp [M, e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rfl
  have hinner_eq : ∀ x y : EuclideanSpace ℝ (Fin n), inner ℝ x y = ∑ β : Fin n, x.ofLp β * y.ofLp β := by
    intro x y
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun β _ => mul_comm _ _
  have hM_sym : ∀ α, (M α).IsSymmetric := by
    intro α x y
    simp_rw [hinner_eq, hM_apply, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun β _ => sum_congr rfl fun γ _ => by rw [hS_sym.sym23 α β γ]; ring
  have hM_comm : ∀ α β, M α * M β = M β * M α := by
    intro α β
    ext x γ
    change (M α (M β x)).ofLp γ = (M β (M α x)).ofLp γ
    simp_rw [hM_apply, mul_sum]
    rw [← sub_eq_zero]
    have hswap : ∑ t : Fin n, ∑ δ : Fin n, S α γ t * (S β t δ * x.ofLp δ) -
        ∑ t : Fin n, ∑ δ : Fin n, S β γ t * (S α t δ * x.ofLp δ) =
        ∑ δ : Fin n, curv S α β γ δ * x.ofLp δ := by
      unfold curv
      simp_rw [sum_mul, ← sum_sub_distrib]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun δ _ => by ring
    rw [hswap]
    exact sum_eq_zero fun δ _ => by rw [hS_comm, zero_mul]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨u, lam, hu_norm, hu_orth, hu_eig⟩ := exists_joint_orthonormal_eigenbasis M hM_sym hM_comm n hdim
  -- Build the orthogonal matrix `U` with entries `U β r = sgn(u r 0) * (u r).ofLp β`.
  have hU_col : ∀ r q : Fin n, ∑ β : Fin n, (u r).ofLp β * (u q).ofLp β = kron r q := by
    intro r q
    rw [← hinner_eq]
    by_cases hrq : r = q
    · subst hrq; simp [kron_self, real_inner_self_eq_norm_sq, hu_norm r]
    · simp [kron, hrq, hu_orth r q hrq]
  let U0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun β r => (u r).ofLp β
  have hU0tU0 : U0ᵀ * U0 = 1 := by
    ext r q; rw [Matrix.mul_apply, Matrix.one_apply]; exact hU_col r q
  have hU0U0t : U0 * U0ᵀ = 1 := mul_eq_one_comm.mp hU0tU0
  have hU_row : ∀ α β : Fin n, ∑ r : Fin n, (u r).ofLp α * (u r).ofLp β = kron α β := by
    intro α β
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A α β) hU0U0t
    simpa [U0, Matrix.mul_apply, Matrix.one_apply, kron] using h
  have hlam_eq : ∀ α r β, ∑ γ : Fin n, S α β γ * (u r).ofLp γ = lam α r * (u r).ofLp β := fun α r β => by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp β) (hu_eig α r)
    simpa [hM_apply] using h
  -- Expand `S α β γ = ∑ r, lam α r * u r β * u r γ`.
  have hS_exp : ∀ α β γ : Fin n, S α β γ = ∑ r : Fin n, lam α r * (u r).ofLp β * (u r).ofLp γ := by
    intro α β γ
    calc
      S α β γ = ∑ δ : Fin n, S α β δ * kron δ γ := (sum_mul_kron γ _).symm
      _ = ∑ δ : Fin n, S α β δ * ∑ r : Fin n, (u r).ofLp δ * (u r).ofLp γ := by
            simp_rw [hU_row]
      _ = ∑ r : Fin n, (∑ δ : Fin n, S α β δ * (u r).ofLp δ) * (u r).ofLp γ := by
            simp_rw [mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun r _ => by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      _ = ∑ r : Fin n, lam α r * (u r).ofLp β * (u r).ofLp γ := by
            simp_rw [hlam_eq]
  -- Define `μ r = ∑ α, lam α r * u r α`; symmetry forces `lam α r = μ r * u r α`.
  let μ : Fin n → ℝ := fun r => ∑ α : Fin n, lam α r * (u r).ofLp α
  have hlam_col : ∀ α r : Fin n, lam α r = μ r * (u r).ofLp α := by
    have horth_t : ∀ r t : Fin n, ∑ α : Fin n, lam α r * (u t).ofLp α = μ r * kron r t := by
      intro r t
      by_cases hrt : r = t
      · subst hrt; simp [kron_self, μ]
      · simp only [kron, hrt, ↓reduceIte, mul_zero]
        have hstep : ∀ α : Fin n, lam α r =
            ∑ β : Fin n, ∑ γ : Fin n, S α β γ * (u r).ofLp β * (u r).ofLp γ := by
          intro α
          simp_rw [show ∀ β γ : Fin n, S α β γ * (u r).ofLp β * (u r).ofLp γ =
            (u r).ofLp β * (S α β γ * (u r).ofLp γ) by intros; ring, ← mul_sum, hlam_eq]
          simp_rw [show ∀ β : Fin n, (u r).ofLp β * (lam α r * (u r).ofLp β) =
            lam α r * ((u r).ofLp β * (u r).ofLp β) by intros; ring, ← mul_sum, hU_col r r, kron_self, mul_one]
        have hsum_t : ∑ α : Fin n, lam α r * (u t).ofLp α =
            ∑ β : Fin n, (u r).ofLp β * (∑ γ : Fin n, (u r).ofLp γ * ∑ α : Fin n, S β γ α * (u t).ofLp α) := by
          simp_rw [hstep, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun β _ => ?_
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun γ _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun α _ => by rw [hS_sym.cyc α β γ]; ring
        rw [hsum_t]
        refine sum_eq_zero fun β _ => ?_
        have hinner0 : ∑ γ : Fin n, (u r).ofLp γ * ∑ α : Fin n, S β γ α * (u t).ofLp α = 0 := by
          simp_rw [hlam_eq, show ∀ γ, (u r).ofLp γ * (lam β t * (u t).ofLp γ) =
            lam β t * ((u r).ofLp γ * (u t).ofLp γ) by intros; ring, ← mul_sum, hU_col r t]
          simp [kron, hrt]
        rw [hinner0, mul_zero]
    intro α r
    calc
      lam α r = ∑ γ : Fin n, lam γ r * kron γ α := (sum_mul_kron α (fun γ => lam γ r)).symm
      _ = ∑ γ : Fin n, lam γ r * ∑ t : Fin n, (u t).ofLp γ * (u t).ofLp α := by simp_rw [hU_row]
      _ = ∑ t : Fin n, (∑ γ : Fin n, lam γ r * (u t).ofLp γ) * (u t).ofLp α := by
            simp_rw [mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun t _ => by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      _ = μ r * (u r).ofLp α := by
            simp_rw [horth_t, show ∀ t, μ r * kron r t * (u t).ofLp α =
              kron r t * (μ r * (u t).ofLp α) by intros; ring, sum_kron_mul]
  -- From `M 0 = I_{m+1}`, `lam 0 r = 1`, hence `μ r * u r 0 = 1`.
  have hprod1 : ∀ r : Fin n, μ r * (u r).ofLp 0 = 1 := by
    intro r
    have hlam0 : lam 0 r = 1 := by
      have h := hu_eig 0 r
      have hid : M 0 (u r) = u r := by
        ext β; rw [hM_apply]; simp [S, liftTensor_zero, sum_kron_mul]
      rw [hid] at h
      have hne : u r ≠ 0 := by
        intro hz; have hn := hu_norm r; rw [hz, norm_zero] at hn; norm_num at hn
      have hsub : (lam 0 r - 1) • u r = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
      linarith [(smul_eq_zero.mp hsub).resolve_right hne]
    rw [← hlam_col 0 r, hlam0]
  -- From `traceVec S = (m + 1) e₀`, `μ r = (m + 1) * u r 0`.
  have htr_rel : ∀ r : Fin n, μ r = ((m : ℝ) + 1) * (u r).ofLp 0 := by
    intro r
    have htr_exp : ∀ γ : Fin n, traceVec S γ = ∑ q : Fin n, μ q * (u q).ofLp γ := by
      intro γ
      unfold traceVec
      simp_rw [hS_exp, hlam_col]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      change ∑ α : Fin n, μ q * (u q).ofLp α * (u q).ofLp α * (u q).ofLp γ = _
      simp_rw [show ∀ α : Fin n, μ q * (u q).ofLp α * (u q).ofLp α * (u q).ofLp γ =
        (μ q * (u q).ofLp γ) * ((u q).ofLp α * (u q).ofLp α) by intros; ring,
        ← mul_sum, hU_col q q, kron_self, mul_one]
    have hdot : ∑ γ : Fin n, traceVec S γ * (u r).ofLp γ = μ r := by
      simp_rw [htr_exp, sum_mul]
      rw [sum_comm]
      simp_rw [show ∀ q γ : Fin n, μ q * (u q).ofLp γ * (u r).ofLp γ =
        μ q * ((u q).ofLp γ * (u r).ofLp γ) by intros; ring, ← mul_sum, hU_col, sum_mul_kron]
    rw [← hdot, Fin.sum_univ_succ]
    simp [S, liftTensor_traceVec_zero, liftTensor_traceVec_succ hH]
  -- Flip signs so every `u' r 0 = 1 / √(m + 1)` and `μ' r = √(m + 1)`.
  let sgn : Fin n → ℝ := fun r => if 0 ≤ (u r).ofLp 0 then 1 else -1
  have hsgn_sq : ∀ r, sgn r ^ 2 = 1 := fun r => by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_cube : ∀ r, sgn r ^ 3 = sgn r := fun r => by dsimp only [sgn]; split_ifs <;> norm_num
  have hu0_sq : ∀ r : Fin n, (u r).ofLp 0 ^ 2 = 1 / ((m : ℝ) + 1) := by
    intro r
    have h1 := hprod1 r
    rw [htr_rel r] at h1
    field_simp
    linarith
  have hu0_pos : ∀ r : Fin n, sgn r * (u r).ofLp 0 = 1 / Real.sqrt ((m : ℝ) + 1) := by
    intro r
    have hnn : 0 ≤ sgn r * (u r).ofLp 0 := by
      dsimp only [sgn]; split_ifs with h <;> nlinarith
    have hsq : (sgn r * (u r).ofLp 0) ^ 2 = (1 / Real.sqrt ((m : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, hsgn_sq, one_mul, hu0_sq, div_pow, one_pow, Real.sq_sqrt (le_of_lt hmp1_pos)]
    exact (sq_eq_sq₀ hnn (by positivity)).mp hsq
  have hμ_val : ∀ r : Fin n, sgn r * μ r = Real.sqrt ((m : ℝ) + 1) := by
    intro r
    rw [htr_rel r, show sgn r * (((m : ℝ) + 1) * (u r).ofLp 0) =
      ((m : ℝ) + 1) * (sgn r * (u r).ofLp 0) by ring, hu0_pos r]
    have hne : Real.sqrt ((m : ℝ) + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmp1_pos)
    field_simp
    exact (Real.sq_sqrt (le_of_lt hmp1_pos)).symm
  -- Extract centered unit regular `m`-simplex `v r a = √((m + 1) / m) * sgn r * u r a.succ`.
  set sc := Real.sqrt (((m : ℝ) + 1) / (m : ℝ))
  have hsc_sq : sc ^ 2 = ((m : ℝ) + 1) / (m : ℝ) := Real.sq_sqrt (by positivity)
  let v : Fin (m + 1) → Fin m → ℝ := fun r a => sc * (sgn r * (u r).ofLp a.succ)
  refine ⟨v, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a
    dsimp only [v]
    rw [← mul_sum]
    have hrow0 := hU_row 0 a.succ
    simp only [kron, (Fin.succ_ne_zero a).symm, ↓reduceIte] at hrow0
    have hmul : ∑ r : Fin n, (sgn r * (u r).ofLp 0) * (sgn r * (u r).ofLp a.succ) = 0 := by
      simpa [show ∀ r, sgn r * (u r).ofLp 0 * (sgn r * (u r).ofLp a.succ) =
        sgn r ^ 2 * ((u r).ofLp 0 * (u r).ofLp a.succ) by intros; ring, hsgn_sq] using hrow0
    simp_rw [hu0_pos, ← mul_sum] at hmul
    have hsum := (mul_eq_zero.mp hmul).resolve_left (by positivity : (1 : ℝ) / Real.sqrt ((m : ℝ) + 1) ≠ 0)
    rw [hsum, mul_zero]
  · intro r
    dsimp only [v]
    have hc := hU_col r r
    rw [Fin.sum_univ_succ, kron_self] at hc
    simp_rw [← sq, hu0_sq r] at hc
    have hrest : ∑ a : Fin m, (u r).ofLp a.succ ^ 2 = (m : ℝ) / ((m : ℝ) + 1) := by
      field_simp at hc ⊢; linarith
    simp_rw [mul_pow, hsgn_sq, one_mul, ← mul_sum, hrest, hsc_sq]
    field_simp
  · intro r q hrq
    dsimp only [v]
    have hc := hU_col r q
    rw [Fin.sum_univ_succ] at hc
    simp only [kron, hrq, ↓reduceIte] at hc
    have h0rq : (sgn r * (u r).ofLp 0) * (sgn q * (u q).ofLp 0) = 1 / ((m : ℝ) + 1) := by
      rw [hu0_pos r, hu0_pos q, ← sq, div_pow, one_pow, Real.sq_sqrt (le_of_lt hmp1_pos)]
    have hrest : ∑ a : Fin m, (sgn r * (u r).ofLp a.succ) * (sgn q * (u q).ofLp a.succ) =
        -(1 : ℝ) / ((m : ℝ) + 1) := by
      have htot := congrArg (fun x => sgn r * sgn q * x) hc
      simp only [mul_zero, mul_add, mul_sum] at htot
      have h0eq : sgn r * sgn q * ((u r).ofLp 0 * (u q).ofLp 0) = 1 / ((m : ℝ) + 1) := by
        linarith [show sgn r * sgn q * ((u r).ofLp 0 * (u q).ofLp 0) =
          sgn r * (u r).ofLp 0 * (sgn q * (u q).ofLp 0) by ring, h0rq]
      rw [h0eq] at htot
      have hsum_eq : ∑ a : Fin m, sgn r * sgn q * ((u r).ofLp a.succ * (u q).ofLp a.succ) =
          ∑ a : Fin m, (sgn r * (u r).ofLp a.succ) * (sgn q * (u q).ofLp a.succ) :=
        sum_congr rfl fun _ _ => by ring
      rw [hsum_eq] at htot
      rw [neg_div]
      linarith
    simp_rw [show ∀ a : Fin m, sc * (sgn r * (u r).ofLp a.succ) * (sc * (sgn q * (u q).ofLp a.succ)) =
      sc ^ 2 * ((sgn r * (u r).ofLp a.succ) * (sgn q * (u q).ofLp a.succ)) by intros; ring,
      ← mul_sum, hrest, hsc_sq]
    field_simp
  · intro a b c
    change S a.succ b.succ c.succ = _
    rw [hS_exp]
    simp_rw [hlam_col]
    unfold simplexCubic
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    dsimp only [v]
    have hs4 : sgn r ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsgn_sq, one_pow]
    have hrew : μ r * (u r).ofLp a.succ * (u r).ofLp b.succ * (u r).ofLp c.succ =
        (sgn r * μ r) * (sgn r * (u r).ofLp a.succ) * (sgn r * (u r).ofLp b.succ) * (sgn r * (u r).ofLp c.succ) := by
      have : sgn r ^ 4 * (μ r * (u r).ofLp a.succ * (u r).ofLp b.succ * (u r).ofLp c.succ) =
          μ r * (u r).ofLp a.succ * (u r).ofLp b.succ * (u r).ofLp c.succ := by rw [hs4, one_mul]
      linarith [this]
    rw [hrew, hμ_val r]
    have hcoeff : Real.sqrt ((m : ℝ) + 1) = ((m : ℝ) * Real.sqrt m / ((m : ℝ) + 1)) * sc ^ 3 := by
      have hsc_pos : 0 < sc := Real.sqrt_pos.mpr (by positivity)
      have hl_nn : 0 ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_nonneg _
      have hr_nn : 0 ≤ ((m : ℝ) * Real.sqrt m / ((m : ℝ) + 1)) * sc ^ 3 := by positivity
      apply (sq_eq_sq₀ hl_nn hr_nn).mp
      rw [Real.sq_sqrt (le_of_lt hmp1_pos), mul_pow, div_pow, mul_pow,
        Real.sq_sqrt (le_of_lt hm_pos), show (sc ^ 3) ^ 2 = (sc ^ 2) ^ 3 by ring, hsc_sq]
      field_simp
    rw [hcoeff]
    ring

/-- **Full scale-free simplex rigidity (`m ≥ 2`):** Every nonzero harmonic symmetric 3-tensor `T`
on `ℝ^m` attaining `commEnergy T = (1 / (m * (m - 1))) * ‖T‖_F⁴` is a positive scalar multiple
of the cubic tensor of a centered unit regular `m`-simplex. -/
theorem harmonic_equality_is_regular_simplex {m : ℕ} (hm : 2 ≤ m)
    {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T) (hH : IsHarmonic T)
    (hnz : 0 < normSq3 T)
    (heq : commEnergy T = (1 / ((m : ℝ) * ((m : ℝ) - 1))) * normSq3 T ^ 2) :
    ∃ (α : ℝ) (v : Fin (m + 1) → Fin m → ℝ), 0 < α ∧ IsRegularSimplex v ∧
      ∀ a b c : Fin m, T a b c = α * simplexCubic v a b c := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set c := Real.sqrt (normSq3 T / ((m : ℝ) * ((m : ℝ) - 1)))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = normSq3 T / ((m : ℝ) * ((m : ℝ) - 1)) := Real.sq_sqrt (by positivity)
  let T0 : Fin m → Fin m → Fin m → ℝ := fun a b d => c⁻¹ * T a b d
  have hT0_sym : IsSym3 T0 :=
    ⟨fun a b d => by simp [T0, hT.sym12], fun a b d => by simp [T0, hT.sym23]⟩
  have hT0_harm : IsHarmonic T0 := fun t => by
    unfold traceVec; simp_rw [T0, ← mul_sum, show ∑ a, T a a t = traceVec T t from rfl, hH t, mul_zero]
  have hT0_norm : normSq3 T0 = (m : ℝ) * ((m : ℝ) - 1) := by
    unfold normSq3; simp_rw [T0, mul_pow, ← mul_sum]
    change (c⁻¹) ^ 2 * normSq3 T = _
    rw [inv_pow, hc_sq]
    field_simp
  have hT0_energy : commEnergy T0 = (m : ℝ) * ((m : ℝ) - 1) := by
    have hcurv : ∀ a b i j, curv T0 a b i j = (c⁻¹) ^ 2 * curv T a b i j := by
      intro a b i j; unfold curv; dsimp only [T0]; rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    unfold commEnergy normSq4
    simp_rw [hcurv, mul_pow, ← mul_sum]
    have : (1 / 2 : ℝ) * (((c⁻¹) ^ 2) ^ 2 * normSq4 (curv T)) = ((c ^ 2) ^ 2)⁻¹ * commEnergy T := by
      unfold commEnergy; ring
    change (1 / 2 : ℝ) * (((c⁻¹) ^ 2) ^ 2 * normSq4 (curv T)) = _
    rw [this, heq, hc_sq]
    field_simp
  obtain ⟨v, hv, hrep⟩ := harmonic_equality_is_regular_simplex_unit hm hT0_sym hT0_harm hT0_norm hT0_energy
  refine ⟨c * ((m : ℝ) * Real.sqrt m / ((m : ℝ) + 1)), v, by positivity, hv, fun a b d => ?_⟩
  have h := congrArg (fun x => c * x) (hrep a b d)
  dsimp only [T0] at h
  rw [mul_inv_cancel_left₀ (ne_of_gt hc_pos), ← mul_assoc] at h
  exact h

/-! ### 4. Lorentzian positive-scalar-curvature constant-curvature twin -/

/-- The cubic tensor `2 x₀³ + 3 x₀ ∑_{i ≥ 1} x_i²` on `ℝ^m` (`m ≥ 2`), corresponding to the
constant-curvature model with opposite sign (`curv T = +constCurv`, `‖h(T)‖² > ‖T‖_F²`). -/
def lorentzianTensor {m : ℕ} (hm : 0 < m) (a b c : Fin m) : ℝ :=
  let z : Fin m := ⟨0, hm⟩
  (if a = z then kron b c else 0) +
  (if b = z then kron a c else 0) +
  (if c = z then kron a b else 0) -
  (if a = z ∧ b = z ∧ c = z then 1 else 0)

theorem lorentzianTensor_isSym3 {m : ℕ} (hm : 0 < m) : IsSym3 (lorentzianTensor hm) where
  sym12 a b c := by unfold lorentzianTensor; simp only [kron_sym]; split_ifs <;> simp_all <;> ring
  sym23 a b c := by unfold lorentzianTensor; simp only [kron_sym]; split_ifs <;> simp_all <;> ring

theorem lorentzianTensor_traceVec {m : ℕ} (hm : 0 < m) (t : Fin m) :
    traceVec (lorentzianTensor hm) t = if t = ⟨0, hm⟩ then (m : ℝ) + 1 else 0 := by
  unfold traceVec lorentzianTensor
  set z : Fin m := ⟨0, hm⟩
  by_cases ht : t = z
  · subst ht
    have hpt : ∀ a : Fin m,
        ((if a = z then kron a z else 0) + (if a = z then kron a z else 0) +
          (if z = z then kron a a else 0) - (if a = z ∧ a = z ∧ z = z then 1 else 0)) =
        1 + (if a = z then 1 else 0) := by
      intro a; by_cases ha : a = z <;> simp [ha, kron] <;> ring
    rw [sum_congr rfl fun a _ => hpt a]
    simp [sum_add_distrib]
  · simp only [ht, ↓reduceIte]
    refine sum_eq_zero fun a _ => ?_
    by_cases ha : a = z <;> simp [ha, ht, kron, eq_comm]

theorem lorentzianTensor_normSq3 {m : ℕ} (hm : 0 < m) :
    normSq3 (lorentzianTensor hm) = 3 * (m : ℝ) + 1 := by
  unfold normSq3 lorentzianTensor
  set z : Fin m := ⟨0, hm⟩
  have hinner : ∀ a b : Fin m,
      ∑ c : Fin m, ((if a = z then kron b c else 0) + (if b = z then kron a c else 0) +
        (if c = z then kron a b else 0) - (if a = z ∧ b = z ∧ c = z then 1 else 0)) ^ 2 =
      if a = z ∧ b = z then 4
      else if a = z ∨ b = z then 1
      else if a = b then 1
      else 0 := by
    intro a b
    by_cases ha : a = z <;> by_cases hb : b = z
    · subst ha hb
      rw [← add_sum_erase _ _ (mem_univ z)]
      have hrest : ∑ c ∈ univ.erase z,
          ((if z = z then kron z c else 0) + (if z = z then kron z c else 0) +
            (if c = z then kron z z else 0) - (if z = z ∧ z = z ∧ c = z then 1 else 0)) ^ 2 = 0 :=
        sum_eq_zero fun c hc => by simp [kron, (mem_erase.mp hc).1, (mem_erase.mp hc).1.symm]
      rw [hrest]; simp [kron]; norm_num
    · subst ha
      rw [← add_sum_erase _ _ (mem_univ b)]
      have hrest : ∑ c ∈ univ.erase b,
          ((if z = z then kron b c else 0) + (if b = z then kron z c else 0) +
            (if c = z then kron z b else 0) - (if z = z ∧ b = z ∧ c = z then 1 else 0)) ^ 2 = 0 :=
        sum_eq_zero fun c hc => by simp [hb, kron, (mem_erase.mp hc).1, (mem_erase.mp hc).1.symm, Ne.symm hb]
      rw [hrest]; simp [hb, kron]
    · subst hb
      rw [← add_sum_erase _ _ (mem_univ a)]
      have hrest : ∑ c ∈ univ.erase a,
          ((if a = z then kron z c else 0) + (if z = z then kron a c else 0) +
            (if c = z then kron a z else 0) - (if a = z ∧ z = z ∧ c = z then 1 else 0)) ^ 2 = 0 :=
        sum_eq_zero fun c hc => by simp [ha, kron, (mem_erase.mp hc).1, (mem_erase.mp hc).1.symm]
      rw [hrest]; simp [ha, kron]
    · rw [← add_sum_erase _ _ (mem_univ z)]
      have hrest : ∑ c ∈ univ.erase z,
          ((if a = z then kron b c else 0) + (if b = z then kron a c else 0) +
            (if c = z then kron a b else 0) - (if a = z ∧ b = z ∧ c = z then 1 else 0)) ^ 2 = 0 :=
        sum_eq_zero fun c hc => by simp [ha, hb, (mem_erase.mp hc).1]
      rw [hrest]; by_cases hab : a = b <;> simp [ha, hb, hab, kron]
  simp only [hinner]
  rw [← add_sum_erase _ _ (mem_univ z)]
  have hz_row : ∑ b : Fin m, (if z = z ∧ b = z then (4 : ℝ) else if z = z ∨ b = z then 1 else if z = b then 1 else 0) =
      (m : ℝ) + 3 := by
    rw [← add_sum_erase _ _ (mem_univ z)]
    have hrest : ∑ b ∈ univ.erase z,
        (if z = z ∧ b = z then (4 : ℝ) else if z = z ∨ b = z then 1 else if z = b then 1 else 0) = (m : ℝ) - 1 := by
      rw [sum_congr rfl fun b hb => by change _ = (1 : ℝ); simp [(mem_erase.mp hb).1]]
      simp [Nat.cast_sub hm]
    rw [hrest]; simp; ring
  have hother : ∑ a ∈ univ.erase z, ∑ b : Fin m,
      (if a = z ∧ b = z then (4 : ℝ) else if a = z ∨ b = z then 1 else if a = b then 1 else 0) =
      2 * ((m : ℝ) - 1) := by
    have hrow : ∀ a ∈ univ.erase z, ∑ b : Fin m,
        (if a = z ∧ b = z then (4 : ℝ) else if a = z ∨ b = z then 1 else if a = b then 1 else 0) = 2 := by
      intro a ha
      have haz : a ≠ z := (mem_erase.mp ha).1
      rw [← add_sum_erase _ _ (mem_univ z), ← add_sum_erase _ _ (mem_erase.mpr ⟨haz, mem_univ a⟩)]
      have hrest : ∑ b ∈ (univ.erase z).erase a,
          (if a = z ∧ b = z then (4 : ℝ) else if a = z ∨ b = z then 1 else if a = b then 1 else 0) = 0 :=
        sum_eq_zero fun b hb => by
          have hba : b ≠ a := (mem_erase.mp hb).1
          have hbz : b ≠ z := (mem_erase.mp (mem_erase.mp hb).2).1
          simp [haz, hbz, hba.symm]
      rw [hrest]; simp [haz]; norm_num
    rw [sum_congr rfl hrow, sum_const, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hm]
    ring
  rw [hz_row, hother]
  ring

theorem lorentzianTensor_curv {m : ℕ} (hm : 0 < m) (a b i j : Fin m) :
    curv (lorentzianTensor hm) a b i j = constCurv a b i j := by
  let z : Fin m := ⟨0, hm⟩
  have hM0 : ∀ p q : Fin m, lorentzianTensor hm z p q = kron p q + kron p z * kron q z := by
    intro p q
    by_cases hp : p = z
    · subst hp
      by_cases hq : q = z
      · subst hq; unfold lorentzianTensor kron; simp [z]
      · unfold lorentzianTensor kron; simp [z, hq, Ne.symm hq]
    · by_cases hq : q = z
      · subst hq; unfold lorentzianTensor kron; simp [z, hp, Ne.symm hp]
      · unfold lorentzianTensor kron; simp [z, hp, hq]
  have hMa : ∀ x : Fin m, x ≠ z → ∀ p q : Fin m,
      lorentzianTensor hm x p q = kron p z * kron x q + kron q z * kron x p := by
    intro x hx p q; unfold lorentzianTensor
    by_cases hp : p = z <;> by_cases hq : q = z <;> simp [z, hx, hp, hq, kron]
  have h0x : ∀ x : Fin m, x ≠ z → ∀ p q : Fin m,
      curv (lorentzianTensor hm) z x p q = constCurv z x p q := by
    intro x hx p q
    unfold curv constCurv
    simp_rw [hM0, hMa x hx, sum_sub_distrib]
    have hx0 : kron z x = 0 := by simp [kron, hx.symm]
    have h1 : ∀ t : Fin m,
        (kron p t + kron p z * kron t z) * (kron t z * kron x q + kron q z * kron x t) =
        kron t z * (2 * kron p z * kron x q) + kron p t * (kron q z * kron x t) +
          kron t z * (kron p z * kron q z * kron x t) := by
      intro t
      by_cases ht : t = z
      · subst ht; rw [kron_self]; ring
      · have h0 : kron t z = 0 := if_neg ht; rw [h0]; ring
    have h2 : ∀ t : Fin m,
        (kron p z * kron x t + kron t z * kron x p) * (kron t q + kron t z * kron q z) =
        kron t z * (2 * kron x p * kron q z) + kron t q * (kron p z * kron x t) +
          kron t z * (kron p z * kron q z * kron x t) := by
      intro t
      by_cases ht : t = z
      · subst ht; rw [kron_self, kron_sym z q]; ring
      · have h0 : kron t z = 0 := if_neg ht; rw [h0]; ring
    simp_rw [h1, h2, sum_add_distrib, kron_sym _ z, kron_sym _ q, sum_kron_mul]
    rw [kron_sym x q]
    ring
  by_cases ha : a = z <;> by_cases hb : b = z
  · subst ha hb; unfold curv constCurv; simp; ring
  · subst ha; exact h0x b hb i j
  · subst hb; rw [curv_skew_left z a i j, h0x a ha i j]; unfold constCurv; ring
  · unfold curv constCurv
    simp_rw [hMa a ha, hMa b hb]
    have hprod : ∀ x y : Fin m, x ≠ z → y ≠ z →
        ∑ t : Fin m, (kron i z * kron x t + kron t z * kron x i) * (kron t z * kron y j + kron j z * kron y t) =
        kron i z * kron j z * kron x y + kron x i * kron y j := by
      intro x y hx hy
      have hterm : ∀ t : Fin m,
          (kron i z * kron x t + kron t z * kron x i) * (kron t z * kron y j + kron j z * kron y t) =
          kron x t * (kron i z * kron j z * kron y t) + kron z t * (kron x i * kron y j) := by
        intro t
        by_cases ht : t = z
        · subst ht; have hx0 : kron x z = 0 := if_neg hx; have hy0 : kron y z = 0 := if_neg hy
          rw [kron_self, hx0, hy0]; ring
        · have h0 : kron t z = 0 := if_neg ht; have h0' : kron z t = 0 := if_neg (Ne.symm ht)
          rw [h0, h0']; ring
      simp_rw [hterm, sum_add_distrib, sum_kron_mul]
      rw [kron_sym y x]
    rw [sum_sub_distrib, hprod a b ha hb, hprod b a hb ha, kron_sym b a]
    ring

/-- **Lorentzian attainment (`m ≥ 2`):** On the positive-scalar-curvature side `‖h‖² > ‖T‖_F²`,
`lorentzianTensor` attains the global scalar-gap lower bound with equality. -/
theorem lorentzianTensor_attains_scalar_gap {m : ℕ} (hm : 2 ≤ m) :
    let T := lorentzianTensor (show 0 < m by omega)
    normSq3 T < normSq1 (traceVec T) ∧
    commEnergy T = (1 / ((m : ℝ) * ((m : ℝ) - 1))) * (normSq3 T - normSq1 (traceVec T)) ^ 2 := by
  have hm0 : 0 < m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  dsimp only
  have hnorm : normSq3 (lorentzianTensor hm0) = 3 * (m : ℝ) + 1 := lorentzianTensor_normSq3 hm0
  have htr : normSq1 (traceVec (lorentzianTensor hm0)) = ((m : ℝ) + 1) ^ 2 := by
    unfold normSq1
    simp_rw [lorentzianTensor_traceVec hm0]
    simp
  have hen : commEnergy (lorentzianTensor hm0) = (m : ℝ) * ((m : ℝ) - 1) := by
    unfold commEnergy normSq4
    simp_rw [lorentzianTensor_curv hm0]
    change (1 / 2 : ℝ) * normSq4 (constCurv (m := m)) = _
    rw [normSq4_constCurv m]
    ring
  rw [hnorm, htr, hen]
  constructor
  · nlinarith
  · have hm0' : (m : ℝ) ≠ 0 := by linarith
    have hm1' : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hm0', hm1']
    ring

end HarmonicCubic
