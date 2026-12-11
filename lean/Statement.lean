import HarmonicCubic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Auditable Top-Level Statements

Six original headline theorems plus six Appendix D conformal-invariance theorems proved in
`HarmonicCubic` with zero `sorry` and standard Lean axioms:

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
7. `main_conformal_curv_and_weyl`: exact Kulkarni-Nomizu shift of `curv` and pointwise
   invariance `weyl (T + 3 σ sym₃(w ⊗ I)) = weyl T` for every symmetric 3-tensor (`m ≥ 3`).
8. `main_weyl_eq_harmonicPart`: `weyl T` equals `weyl` of its harmonic projection `T_∘` (`m ≥ 3`).
9. `main_alpha_zero_conformal_lift`: exact strictly convex quadratic `L_{0, γ}(T(u, w))` and
   unique strict interior minimizer `u⋆(γ)` (with `‖h⋆‖² > 1`) for every `γ > 0`, `W₀ > 0`.
10. `main_ricci0_shift_law`: exact general shift formula for `ricci0 (T + 3 σ sym₃(w ⊗ I))`
    and exact norm-squared law linear in `T₀(w, w, w)` on any unit harmonic Einstein cubic `T₀`.
11. `main_rank_one_spike_minimizer`: for every `n ≥ 3`, sharp global minimum
    `-(n - 2) / √(n(n - 1))` of `∑ λ_i³` over traceless unit vectors `λ ∈ ℝ^n`, with exact
    equality iff `λ` is a rank-1 spike `rankOneSpike i₀`.
12. `main_fox_conformal_extension_noncritical`: unit-normalized Fox conformal extension
    `n → n + 1` (`arXiv:2004.12343v2`, Lemma `confextensionlemma`) is harmonic Killing-Einstein,
    satisfies `‖W(c T_p + s H_e)‖_F² = c⁴ ‖W(T₀)‖_F²`, and has strictly negative directional
    derivative `-2 c_f³ s_f ‖W(T₀)‖_F² < 0` along the unit harmonic great circle for every
    `(α, γ)` whenever `0 < ‖W(T₀)‖_F²`.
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

/-! ### Appendix D: Conformal Weyl shift invariance, `Ric₀` selection, and Fox extension -/

theorem main_conformal_curv_and_weyl {m : ℕ} (hm : 3 ≤ m) {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsSym3 T) (w : Fin m → ℝ) (σ : ℝ) :
    let T' := conformalShift T w σ
    let B : Fin m → Fin m → ℝ :=
      fun p q => σ * sliceMul T w p q + σ ^ 2 * (w p * w q + (1 / 2 : ℝ) * normSq1 w * kron p q)
    IsSym3 T' ∧
    (∀ t : Fin m, traceVec T' t = traceVec T t + ((m : ℝ) + 2) * σ * w t) ∧
    (∀ a b i j : Fin m, curv T' a b i j = curv T a b i j + knId B a b i j) ∧
    (∀ a b i j : Fin m, weyl T' a b i j = weyl T a b i j) :=
  ⟨conformalShift_isSym3 hT w σ,
   traceVec_conformalShift hT w σ,
   curv_conformalShift hT w σ,
   weyl_conformalShift hm hT w σ⟩

theorem main_weyl_eq_harmonicPart {m : ℕ} (hm : 3 ≤ m) {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsSym3 T) :
    IsSym3 (harmonicPart T) ∧
    IsHarmonic (harmonicPart T) ∧
    (∀ a b i j : Fin m, weyl (harmonicPart T) a b i j = weyl T a b i j) :=
  ⟨harmonicPart_isSym3 hT, harmonicPart_isHarmonic hT, weyl_harmonicPart hm hT⟩

theorem main_alpha_zero_conformal_lift {m : ℕ} (hm : 3 ≤ m)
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
        curvEnergy 0 γ (conformalLift T₀ w uStar) < curvEnergy 0 γ (conformalLift T₀ w u))) :=
  alpha_zero_conformal_lift hm hT₀ hH hN hw γ

theorem main_ricci0_shift_law {m : ℕ} (hm : 3 ≤ m)
    {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T) (w : Fin m → ℝ) (σ : ℝ) :
    (∀ b j : Fin m,
      ricci0 (conformalShift T w σ) b j =
        ricci0 T b j
          + ((m : ℝ) - 2) * σ * (sliceMul T w b j - (inner1 (traceVec T) w / (m : ℝ)) * kron b j)
          + ((m : ℝ) - 2) * σ ^ 2 * (w b * w j - (normSq1 w / (m : ℝ)) * kron b j)) ∧
    (IsHarmonic T → (∀ b j : Fin m, gram T b j = (1 / (m : ℝ)) * kron b j) →
      normSq1 w = 1 → ∀ c : ℝ,
        normSq2 (ricci0 (conformalShift (scale3 c T) w σ)) =
          (((m : ℝ) - 2) * σ) ^ 2 *
            (c ^ 2 / (m : ℝ) + σ ^ 2 * (((m : ℝ) - 1) / (m : ℝ)) + 2 * c * σ * cubicForm T w)) :=
  ⟨ricci0_conformalShift hm hT w σ,
   fun hH hG hw c => normSq2_ricci0_conformalShift_einstein hm hT hH hG hw c σ⟩

theorem main_rank_one_spike_minimizer {n : ℕ} (hn : 3 ≤ n) {lam : Fin n → ℝ}
    (htr : ∑ i : Fin n, lam i = 0) (hnrm : ∑ i : Fin n, lam i ^ 2 = 1) :
    -(((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) ≤ ∑ i : Fin n, lam i ^ 3 ∧
    (∑ i : Fin n, lam i ^ 3 = -(((n : ℝ) - 2) / Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))) ↔
      ∃ i₀ : Fin n, lam = rankOneSpike i₀) :=
  rank_one_spike_cube_min hn htr hnrm

theorem main_fox_conformal_extension_noncritical {n : ℕ} (hn : 3 ≤ n)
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
    (0 < normSq4 (weyl T₀) → -2 * cF ^ 3 * sF * normSq4 (weyl T₀) < 0) :=
  fox_conformal_extension_noncritical hn hT₀ hH hG
