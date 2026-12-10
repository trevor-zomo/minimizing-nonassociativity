import HarmonicCubic

/-!
# Auditable Top-Level Statements

Six headline theorems proved in `HarmonicCubic` with zero `sorry` and standard Lean axioms:

1. `main_weyl_ricci_scalar`: exact global non-associativity decomposition for every symmetric
   3-tensor `T` on `ℝ^m` (`m ≥ 3`).
2. `main_dim_two_identity_and_bounds`: exact `m = 2` identity `L(T) = (1/2) (‖T‖_F² - ‖h(T)‖²)²`
   and sharp range bounds (`1/2` overall, `1/18` on the trace-dominated sector).
3. `main_harmonic_bounds`: for every `m ≥ 2` and harmonic symmetric 3-tensor `T`,
   `L(T) ≥ (1 / (m - 1)) ‖G(T)‖_F² ≥ (1 / (m (m - 1))) ‖T‖_F⁴` and
   `tetContraction T ≤ ((m - 2) / (m - 1)) ‖G(T)‖_F²`.
4. `main_simplex_attainment`: for every `m ≥ 2`, the explicit Householder regular `m`-simplex
   is harmonic, nonzero, and achieves exact equality `L(T) = (1 / (m (m - 1))) ‖T‖_F⁴`.
5. `main_harmonic_rigidity`: for every `m ≥ 2`, *every* nonzero harmonic symmetric 3-tensor
   attaining `L(T) = (1 / (m (m - 1))) ‖T‖_F⁴` lifts to a flat commuting (ODECO) 3-tensor on
   `ℝ^{m+1}` and is a positive scalar multiple of a centered unit regular `m`-simplex cubic.
6. `main_lorentzian_twin`: for every `m ≥ 2`, `2 x₀³ + 3 x₀ ∑_{i ≥ 1} x_i²` has opposite-sign
   constant curvature `+constCurv` (`‖h‖² > ‖T‖_F²`) and attains the global scalar-gap bound.
-/

open HarmonicCubic

theorem main_weyl_ricci_scalar {m : ℕ} (hm : 3 ≤ m) {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsSym3 T) :
    commEnergy T =
      (1 / 2 : ℝ) * normSq4 (weyl T)
        + (2 / ((m : ℝ) - 2)) * normSq2 (ricci0 T)
        + (1 / ((m : ℝ) * ((m : ℝ) - 1))) * (normSq3 T - normSq1 (traceVec T)) ^ 2 :=
  commEnergy_eq_weyl_ricci_scalar hm hT

theorem main_dim_two_identity_and_bounds {T : Fin 2 → Fin 2 → Fin 2 → ℝ} (hT : IsSym3 T) :
    commEnergy T = (1 / 2 : ℝ) * (normSq3 T - normSq1 (traceVec T)) ^ 2 ∧
    0 ≤ commEnergy T ∧
    commEnergy T ≤ (1 / 2 : ℝ) * normSq3 T ^ 2 ∧
    (normSq3 T ≤ normSq1 (traceVec T) → commEnergy T ≤ (1 / 18 : ℝ) * normSq3 T ^ 2) :=
  ⟨commEnergy_eq_two hT, m2_commEnergy_bounds hT⟩

theorem main_harmonic_bounds {m : ℕ} (hm : 2 ≤ m) {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsSym3 T) (hH : IsHarmonic T) :
    (1 / ((m : ℝ) - 1)) * normSq2 (gram T) ≤ commEnergy T ∧
    (1 / ((m : ℝ) * ((m : ℝ) - 1))) * normSq3 T ^ 2 ≤ commEnergy T ∧
    tetContraction T ≤ (((m : ℝ) - 2) / ((m : ℝ) - 1)) * normSq2 (gram T) :=
  ⟨harmonic_commEnergy_ge_gram hm hT hH,
   harmonic_commEnergy_ge_norm hm hT hH,
   harmonic_tet_le_gram hm hT hH⟩

theorem main_simplex_attainment {m : ℕ} (hm : 2 ≤ m) :
    let v := simplexVertex m
    let T := simplexCubic v
    IsRegularSimplex v ∧
    IsSym3 T ∧
    IsHarmonic T ∧
    0 < normSq3 T ∧
    commEnergy T = (1 / ((m : ℝ) * ((m : ℝ) - 1))) * normSq3 T ^ 2 :=
  let hv := simplexVertex_isRegular (show 1 ≤ m by omega)
  let ⟨hpos, heq⟩ := simplexCubic_attains_bound hm hv
  ⟨hv, simplexCubic_isSym3 _, simplexCubic_isHarmonic hv, hpos, heq⟩

theorem main_harmonic_rigidity {m : ℕ} (hm : 2 ≤ m) {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsSym3 T) (hH : IsHarmonic T) (hnz : 0 < normSq3 T)
    (heq : commEnergy T = (1 / ((m : ℝ) * ((m : ℝ) - 1))) * normSq3 T ^ 2) :
    ∃ (α : ℝ) (v : Fin (m + 1) → Fin m → ℝ), 0 < α ∧ IsRegularSimplex v ∧
      ∀ a b c : Fin m, T a b c = α * simplexCubic v a b c :=
  harmonic_equality_is_regular_simplex hm hT hH hnz heq

theorem main_lorentzian_twin {m : ℕ} (hm : 2 ≤ m) :
    let T := lorentzianTensor (show 0 < m by omega)
    IsSym3 T ∧
    (∀ a b i j, curv T a b i j = constCurv a b i j) ∧
    normSq3 T < normSq1 (traceVec T) ∧
    commEnergy T = (1 / ((m : ℝ) * ((m : ℝ) - 1))) * (normSq3 T - normSq1 (traceVec T)) ^ 2 :=
  let hm0 : 0 < m := by omega
  let ⟨hlt, heq⟩ := lorentzianTensor_attains_scalar_gap hm
  ⟨lorentzianTensor_isSym3 hm0, lorentzianTensor_curv hm0, hlt, heq⟩
