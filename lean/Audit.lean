import Statement
import Mathlib.Tactic.FinCases

#print axioms main_weyl_ricci_scalar
#print axioms main_dim_two_identity_and_bounds
#print axioms main_harmonic_bounds
#print axioms main_simplex_attainment
#print axioms main_harmonic_rigidity
#print axioms main_lorentzian_twin
#print axioms main_conformal_curv_and_weyl
#print axioms main_weyl_eq_harmonicPart
#print axioms main_alpha_zero_conformal_lift
#print axioms main_ricci0_shift_law
#print axioms main_rank_one_spike_minimizer
#print axioms main_fox_conformal_extension_noncritical
#print axioms HarmonicCubic.curv_bianchi
#print axioms HarmonicCubic.curv_pair_sym
#print axioms HarmonicCubic.commEnergy_eq_gram_sub_tet
#print axioms HarmonicCubic.harmonic_commEnergy_eq_iff
#print axioms HarmonicCubic.liftTensor_comm_zero
#print axioms HarmonicCubic.normSq1_traceVec_le

/-! ### Non-vacuity witnesses and ablation checks for Appendix D -/

open HarmonicCubic Finset

/-- Nontrivial witness (`m = 3`, explicit `x₀ x₁ x₂` harmonic Einstein cubic normalized to unit norm):
satisfies all hypotheses of `main_ricci0_shift_law` (Einstein branch), `main_alpha_zero_conformal_lift`,
and `main_fox_conformal_extension_noncritical` jointly. -/
private noncomputable def xyzUnit (a b c : Fin 3) : ℝ :=
  if a ≠ b ∧ b ≠ c ∧ a ≠ c then 1 / Real.sqrt 6 else 0

example :
    IsSym3 xyzUnit ∧
    IsHarmonic xyzUnit ∧
    normSq3 xyzUnit = 1 ∧
    (∀ b j : Fin 3, gram xyzUnit b j = (1 / 3 : ℝ) * kron b j) ∧
    normSq1 (lastBasis 2) = 1 := by
  have hi6 : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = (1 / 6 : ℝ) := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro a b c <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [xyzUnit]
  · intro t; fin_cases t <;> simp [traceVec, xyzUnit]
  · simp [normSq3, Fin.sum_univ_three, xyzUnit]; norm_num
  · intro b j; fin_cases b <;> fin_cases j <;>
      simp [gram, kron, Fin.sum_univ_three, xyzUnit, hi6] <;> norm_num
  · simp [normSq1, lastBasis, kron]

/-- Ablation: `conformalShift` genuinely changes `curv` and `ricci0` (on `T = 0`, `w = e₂`, `σ = 1`
at `m = 3`), while `weyl` remains identically zero. -/
example :
    let T0 : Fin 3 → Fin 3 → Fin 3 → ℝ := fun _ _ _ => 0
    let T1 := conformalShift T0 (lastBasis 2) 1
    ricci0 T1 (Fin.last 2) (Fin.last 2) = (2 / 3 : ℝ) ∧
    ricci0 T0 (Fin.last 2) (Fin.last 2) = 0 ∧
    (∀ a b i j : Fin 3, weyl T1 a b i j = weyl T0 a b i j) := by
  have hsym : IsSym3 (fun _ _ _ : Fin 3 => (0 : ℝ)) := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hr := (main_ricci0_shift_law (by norm_num : 3 ≤ 3) hsym (lastBasis 2) 1).1 (Fin.last 2) (Fin.last 2)
  have hw := (main_conformal_curv_and_weyl (by norm_num : 3 ≤ 3) hsym (lastBasis 2) 1).2.2.2
  have h0 : ricci0 (fun _ _ _ : Fin 3 => (0 : ℝ)) (Fin.last 2) (Fin.last 2) = 0 := by
    simp [ricci0, scalarCurv, ricci, curv]
  refine ⟨?_, h0, hw⟩
  rw [hr, h0]
  simp [sliceMul, inner1, traceVec, normSq1, lastBasis, kron]
  norm_num

/-- Non-vacuity and strict separation for `main_rank_one_spike_minimizer` at `n = 3`. -/
example :
    let s : Fin 3 → ℝ := rankOneSpike (Fin.last 2)
    let v : Fin 3 → ℝ := ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]
    (∑ i, s i = 0 ∧ ∑ i, s i ^ 2 = 1 ∧ ∑ i, s i ^ 3 = -(1 / Real.sqrt 6)) ∧
    (∑ i, v i = 0 ∧ ∑ i, v i ^ 2 = 1 ∧ -(1 / Real.sqrt 6) < ∑ i, v i ^ 3) := by
  have h6 : (3 : ℝ) * ((3 : ℝ) - 1) = 6 := by norm_num
  have hs6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp [rankOneSpike, Fin.sum_univ_three, h6]; ring
  · simp [rankOneSpike, Fin.sum_univ_three, h6]; field_simp; linarith
  · simp [rankOneSpike, Fin.sum_univ_three, h6]; field_simp; nlinarith
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three]; field_simp; linarith
  · simp [Fin.sum_univ_three]
    have h0 : (Real.sqrt 2 ^ 3)⁻¹ + (-(Real.sqrt 2)⁻¹) ^ 3 = 0 := by ring
    rw [h0]
    exact neg_lt_zero.mpr (inv_pos.mpr hs6_pos)

/-- Non-Weyl-flat unit harmonic witness in `m = 4`: `(1/2)(x₀³ - 3 x₀ x₁²)` gives `‖W‖_F² = 1/3 > 0`,
jointly satisfying the `0 < W₀` branch of `main_alpha_zero_conformal_lift` (and confirming `weyl` is
nontrivial for `conformalShift`). -/
private noncomputable def harm4NonFlat (a b c : Fin 4) : ℝ :=
  if a = 0 ∧ b = 0 ∧ c = 0 then (1 / 2 : ℝ)
  else if (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0) then -(1 / 2 : ℝ)
  else 0

example :
    IsSym3 harm4NonFlat ∧
    IsHarmonic harm4NonFlat ∧
    normSq3 harm4NonFlat = 1 ∧
    normSq1 (lastBasis 3) = 1 ∧
    0 < (1 / 2 : ℝ) * normSq4 (weyl harm4NonFlat) := by
  have hsym : IsSym3 harm4NonFlat := by
    constructor <;> intro a b c <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [harm4NonFlat]
  have hhar : IsHarmonic harm4NonFlat := by
    intro t; fin_cases t <;> simp [traceVec, harm4NonFlat, Fin.sum_univ_four]
  have hnorm : normSq3 harm4NonFlat = 1 := by
    simp [normSq3, harm4NonFlat, Fin.sum_univ_four]; norm_num
  have hw_pos : 0 < (1 / 2 : ℝ) * normSq4 (weyl harm4NonFlat) := by
    have hweyl_pt : weyl harm4NonFlat 0 1 0 1 ≠ 0 := by
      simp [weyl, curv, ricci0, scalarCurv, ricci, knId, constCurv, kron, harm4NonFlat,
        Fin.sum_univ_four]
      norm_num
    have hsq : 0 < weyl harm4NonFlat 0 1 0 1 ^ 2 := sq_pos_of_ne_zero hweyl_pt
    have hle : weyl harm4NonFlat 0 1 0 1 ^ 2 ≤ normSq4 (weyl harm4NonFlat) := by
      unfold normSq4
      refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _) (mem_univ 0))
      refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _) (mem_univ 1))
      refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ 0))
      exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ 1)
    linarith
  exact ⟨hsym, hhar, hnorm, by simp [normSq1, lastBasis, kron], hw_pos⟩
