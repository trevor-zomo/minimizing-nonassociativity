import HarmonicCubic.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact Weyl–Ricci–Scalar Identity and Sharp Harmonic Commutator Bounds

For every symmetric 3-tensor `T` on `ℝ^m`:
- If `m = 2`: `commEnergy T = (1 / 2) * (‖T‖_F² - ‖h(T)‖²)²`.
- If `m ≥ 3`:
  `commEnergy T = (1 / 2) * ‖W(T)‖_F² + (2 / (m - 2)) * ‖Ric₀(T)‖_F²`
  `               + (1 / (m * (m - 1))) * (‖T‖_F² - ‖h(T)‖²)²`.

Immediate corollaries for every `m ≥ 2`:
- `commEnergy_ge_scalar_gap`: `commEnergy T ≥ (1 / (m * (m - 1))) * (‖T‖_F² - ‖h(T)‖²)²`.
- `harmonic_commEnergy_ge_gram`: if `h(T) = 0`, `commEnergy T ≥ (1 / (m - 1)) * ‖G(T)‖_F²`.
- `harmonic_tet_le_gram`: if `h(T) = 0`, `tetContraction T ≤ ((m - 2) / (m - 1)) * ‖G(T)‖_F²`.
- `harmonic_commEnergy_ge_norm`: if `h(T) = 0`, `commEnergy T ≥ (1 / (m * (m - 1))) * ‖T‖_F⁴`.
- `harmonic_commEnergy_eq_iff`: equality holds iff `curv T = -(‖T‖_F² / (m * (m - 1))) * constCurv`.
- `m2_commEnergy_range`: for `m = 2`, `0 ≤ commEnergy T ≤ (1 / 2) * ‖T‖_F⁴`, with trace-peak `1 / 18`.
-/

namespace HarmonicCubic

open Finset

variable {m : ℕ}

private theorem sq_sum_le_card_mul_sum_sq' {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∀ i j : α, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := fun _ _ => by ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  have h1 : ∑ i ∈ s, ∑ _j ∈ s, f i ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
    simp [← mul_sum]
  have h2 : ∑ _i ∈ s, ∑ j ∈ s, f j ^ 2 = (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 := by
    simp
  rw [h1, h2] at h
  have h3' : ∑ i ∈ s, f i * ∑ j ∈ s, f j = (∑ i ∈ s, f i) ^ 2 := by rw [← sum_mul, sq]
  rw [h3'] at h
  linarith

private theorem sum_ricci0_diag (_hT : IsSym3 (T : Fin m → Fin m → Fin m → ℝ)) (hm : 0 < m) :
    ∑ i : Fin m, ricci0 T i i = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  unfold ricci0
  simp_rw [kron_self, mul_one, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change scalarCurv T - (m : ℝ) * (scalarCurv T / (m : ℝ)) = 0
  field_simp
  ring

private theorem ricci0_sym {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T) (i j : Fin m) :
    ricci0 T i j = ricci0 T j i := by
  unfold ricci0
  rw [ricci_sym hT, kron_sym]

private theorem inner_curv_knId {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T)
    {A : Fin m → Fin m → ℝ} (hA : ∀ i j, A i j = A j i) :
    ∑ a, ∑ b, ∑ i, ∑ j, curv T a b i j * knId A a b i j =
      4 * ∑ b, ∑ j, ricci T b j * A b j := by
  have h1 : ∑ a, ∑ b, ∑ i, ∑ j, curv T a b i j * (A a i * kron b j) =
      ∑ b, ∑ j, ricci T b j * A b j := by
    calc
      ∑ a, ∑ b, ∑ i, ∑ j, curv T a b i j * (A a i * kron b j)
          = ∑ a, ∑ b, ∑ i, curv T a b i b * A a i := by
            refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
            simp_rw [show ∀ j, curv T a b i j * (A a i * kron b j) = kron b j * (curv T a b i j * A a i) by intro j; ring,
              sum_kron_mul]
      _ = ∑ a, ∑ i, (∑ b, curv T b a b i) * A a i := by
            refine sum_congr rfl fun a _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun b _ => ?_
            rw [curv_skew_left b a i b, curv_skew_right hT b a i b]
      _ = ∑ b, ∑ j, ricci T b j * A b j := rfl
  have h2 : ∑ a, ∑ b, ∑ i, ∑ j, curv T a b i j * (A a j * kron b i) =
      -(∑ b, ∑ j, ricci T b j * A b j) := by
    rw [← h1, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [curv_skew_right hT a b i j]; ring
  have h3 : ∑ a, ∑ b, ∑ i, ∑ j, curv T a b i j * (kron a i * A b j) =
      ∑ b, ∑ j, ricci T b j * A b j := by
    rw [sum_comm]
    refine (sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_).trans h1
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
      rw [curv_skew_left b a i j, curv_skew_right hT b a i j]; ring
  have h4 : ∑ a, ∑ b, ∑ i, ∑ j, curv T a b i j * (kron a j * A b i) =
      -(∑ b, ∑ j, ricci T b j * A b j) := by
    rw [← h3, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [curv_skew_right hT a b i j]; ring
  have _ := hA
  simp only [knId, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [h1, h2, h3, h4]
  ring

private theorem inner_curv_constCurv {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T) :
    ∑ a, ∑ b, ∑ i, ∑ j, curv T a b i j * constCurv a b i j = 2 * scalarCurv T := by
  have h := inner_curv_knId hT (A := kron) kron_sym
  have hkn : ∀ a b i j : Fin m, knId kron a b i j = 2 * constCurv a b i j := by
    intro a b i j; unfold knId constCurv; ring
  simp_rw [hkn, show ∀ x y : ℝ, x * (2 * y) = 2 * (x * y) by intros; ring, ← mul_sum] at h
  have hr : ∑ b : Fin m, ∑ j : Fin m, ricci T b j * kron b j = scalarCurv T := by
    unfold scalarCurv
    exact sum_congr rfl fun b _ => by simp_rw [kron_sym b, sum_mul_kron]
  rw [hr] at h
  linarith

private theorem inner_knId_sym {A : Fin m → Fin m → ℝ}
    (hA : ∀ i j, A i j = A j i) (htr : ∑ i : Fin m, A i i = 0) :
    normSq4 (knId A) = 4 * ((m : ℝ) - 2) * normSq2 A := by
  -- Expand each of the 16 cross-terms via `kron` elimination using symmetry and tracelessness.
  unfold normSq4 knId normSq2
  have hrow : ∀ a b i j : Fin m,
      (A a i * kron b j - A a j * kron b i + kron a i * A b j - kron a j * A b i) ^ 2 =
        (A a i ^ 2 * kron b j ^ 2 + A a j ^ 2 * kron b i ^ 2 +
         kron a i ^ 2 * A b j ^ 2 + kron a j ^ 2 * A b i ^ 2)
        - 2 * (A a i * A a j * (kron b j * kron b i) + A b j * A b i * (kron a i * kron a j)
             + A a i * A b i * (kron b j * kron a j) + A a j * A b j * (kron b i * kron a i))
        + 2 * (A a i * A b j * (kron b j * kron a i) + A a j * A b i * (kron b i * kron a j)) := by
    intros; ring
  simp_rw [hrow, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have sA2 : ∑ a : Fin m, ∑ i : Fin m, A a i ^ 2 = ∑ i, ∑ j, A i j ^ 2 := rfl
  have t1 : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m, A a i ^ 2 * kron b j ^ 2 = (m : ℝ) * ∑ i, ∑ j, A i j ^ 2 := by
    simp_rw [← mul_sum, sum_kron_sq, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have t2 : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m, A a j ^ 2 * kron b i ^ 2 = (m : ℝ) * ∑ i, ∑ j, A i j ^ 2 := by
    refine (sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm).trans t1
  have t3 : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m, kron a i ^ 2 * A b j ^ 2 = (m : ℝ) * ∑ i, ∑ j, A i j ^ 2 := by
    rw [sum_comm]
    refine (sum_congr rfl fun b _ => sum_congr rfl fun a _ => sum_comm).trans ?_
    simp_rw [mul_comm (kron _ _ ^ 2)]
    exact t1
  have t4 : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m, kron a j ^ 2 * A b i ^ 2 = (m : ℝ) * ∑ i, ∑ j, A i j ^ 2 := by
    refine (sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm).trans t3
  have c1 : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m, A a i * A a j * (kron b j * kron b i) = ∑ i, ∑ j, A i j ^ 2 := by
    refine sum_congr rfl fun a _ => ?_
    simp_rw [show ∀ b i j, A a i * A a j * (kron b j * kron b i) = kron b j * (kron b i * (A a i * A a j)) by intros; ring,
      sum_kron_mul, sq]
  have c2 : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m, A b j * A b i * (kron a i * kron a j) = ∑ i, ∑ j, A i j ^ 2 := by
    rw [sum_comm]
    refine (sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_).trans c1
    rw [sum_comm]
  have c3 : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m, A a i * A b i * (kron b j * kron a j) = ∑ i, ∑ j, A i j ^ 2 := by
    have hstep : ∀ a b : Fin m, ∑ i : Fin m, ∑ j : Fin m, A a i * A b i * (kron b j * kron a j) =
        kron a b * ∑ i : Fin m, A a i * A b i := by
      intro a b
      rw [sum_comm]
      simp_rw [show ∀ j i, A a i * A b i * (kron b j * kron a j) = kron a j * (kron b j * (A a i * A b i)) by intros; ring,
        ← mul_sum, sum_kron_mul, kron_sym b a]
    simp_rw [hstep, sum_kron_mul, sq]
  have c4 : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m, A a j * A b j * (kron b i * kron a i) = ∑ i, ∑ j, A i j ^ 2 := by
    refine (sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm).trans c3
  have d1 : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m, A a i * A b j * (kron b j * kron a i) = 0 := by
    have hstep : ∀ a b : Fin m, ∑ i : Fin m, ∑ j : Fin m, A a i * A b j * (kron b j * kron a i) =
        A a a * A b b := by
      intro a b
      simp_rw [show ∀ i j, A a i * A b j * (kron b j * kron a i) = kron b j * (kron a i * (A a i * A b j)) by intros; ring,
        sum_kron_mul]
    simp_rw [hstep, ← mul_sum, htr, mul_zero, sum_const_zero]
  have d2 : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m, A a j * A b i * (kron b i * kron a j) = 0 := by
    refine (sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm).trans d1
  have _ := hA
  simp only [sum_add_distrib]
  rw [t1, t2, t3, t4, c1, c2, c3, c4, d1, d2]
  ring

private theorem inner_knId_constCurv {A : Fin m → Fin m → ℝ}
    (htr : ∑ i : Fin m, A i i = 0) :
    ∑ a, ∑ b, ∑ i, ∑ j, knId A a b i j * constCurv a b i j = 0 := by
  have h1 : ∀ a b : Fin m, ∑ i, ∑ j, A a i * kron b j * (kron a i * kron b j) = A a a := by
    intro a b
    simp [kron]
  have h2 : ∀ a b : Fin m, ∑ i, ∑ j, A a i * kron b j * (kron a j * kron b i) = kron a b * A a b := by
    intro a b
    by_cases hab : a = b <;> simp [kron, hab, Ne.symm]
  have h3 : ∀ a b : Fin m, ∑ i, ∑ j, A a j * kron b i * (kron a i * kron b j) = kron a b * A a b := by
    intro a b
    by_cases hab : a = b <;> simp [kron, hab, Ne.symm]
  have h4 : ∀ a b : Fin m, ∑ i, ∑ j, A a j * kron b i * (kron a j * kron b i) = A a a := by
    intro a b
    simp [kron]
  have h5 : ∀ a b : Fin m, ∑ i, ∑ j, kron a i * A b j * (kron a i * kron b j) = A b b := by
    intro a b
    simp [kron]
  have h6 : ∀ a b : Fin m, ∑ i, ∑ j, kron a i * A b j * (kron a j * kron b i) = kron a b * A b a := by
    intro a b
    by_cases hab : a = b <;> simp [kron, hab]
  have h7 : ∀ a b : Fin m, ∑ i, ∑ j, kron a j * A b i * (kron a i * kron b j) = kron a b * A b a := by
    intro a b
    by_cases hab : a = b <;> simp [kron, hab]
  have h8 : ∀ a b : Fin m, ∑ i, ∑ j, kron a j * A b i * (kron a j * kron b i) = A b b := by
    intro a b
    simp [kron]
  have hpair : ∀ a b : Fin m, ∑ i, ∑ j, knId A a b i j * constCurv a b i j =
      2 * (A a a + A b b) - 2 * kron a b * (A a b + A b a) := by
    intro a b
    unfold knId constCurv
    simp only [mul_sub, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    ring
  simp only [hpair, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp_rw [show ∀ a b : Fin m, 2 * kron a b * (A a b + A b a) = kron a b * (2 * (A a b + A b a)) by intros; ring,
    sum_kron_mul, ← mul_sum, sum_add_distrib]
  simp [htr, ← mul_sum]

theorem normSq4_constCurv (m : ℕ) :
    normSq4 (constCurv (m := m)) = 2 * (m : ℝ) * ((m : ℝ) - 1) := by
  unfold normSq4 constCurv
  have hpair : ∀ a b : Fin m, ∑ i : Fin m, ∑ j : Fin m, (kron a i * kron b j - kron a j * kron b i) ^ 2 =
      2 - 2 * kron a b := by
    intro a b
    have hexp : ∀ i j : Fin m, (kron a i * kron b j - kron a j * kron b i) ^ 2 =
        kron a i ^ 2 * kron b j ^ 2 - 2 * (kron a i * kron b j * kron a j * kron b i) +
          kron a j ^ 2 * kron b i ^ 2 := by intros; ring
    simp only [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    by_cases hab : a = b
    · subst hab; simp [kron]; norm_num
    · simp [kron, hab, Ne.symm]; norm_num
  simp only [hpair, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, show ∀ a : Fin m, ∑ b : Fin m, kron a b = 1 by intro a; simp [kron], mul_one]
  ring

/-- **Exact Global Weyl–Ricci–Scalar Decomposition (`m ≥ 3`).**
For *every* symmetric 3-tensor `T` on `ℝ^m` (not necessarily harmonic):
`commEnergy T = (1/2) ‖W(T)‖_F² + (2/(m-2)) ‖Ric₀(T)‖_F² + (1/(m(m-1))) (‖T‖_F² - ‖h(T)‖²)²`. -/
theorem commEnergy_eq_weyl_ricci_scalar (hm : 3 ≤ m) {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsSym3 T) :
    commEnergy T =
      (1 / 2 : ℝ) * normSq4 (weyl T)
        + (2 / ((m : ℝ) - 2)) * normSq2 (ricci0 T)
        + (1 / ((m : ℝ) * ((m : ℝ) - 1))) * (normSq3 T - normSq1 (traceVec T)) ^ 2 := by
  have hm0 : 0 < m := by omega
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm2 : (m : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set α : ℝ := 1 / ((m : ℝ) - 2)
  set β : ℝ := scalarCurv T / ((m : ℝ) * ((m : ℝ) - 1))
  have htr0 : ∑ i : Fin m, ricci0 T i i = 0 := sum_ricci0_diag hT hm0
  have hsym0 : ∀ i j, ricci0 T i j = ricci0 T j i := ricci0_sym hT
  have hR_ric0 : ∑ b, ∑ j, ricci T b j * ricci0 T b j = normSq2 (ricci0 T) := by
    have hdiff : ∑ b, ∑ j, (ricci T b j - ricci0 T b j) * ricci0 T b j = 0 := by
      unfold ricci0
      simp_rw [show ∀ b j : Fin m,
        (ricci T b j - (ricci T b j - scalarCurv T / (m : ℝ) * kron b j)) *
          (ricci T b j - scalarCurv T / (m : ℝ) * kron b j) =
        (scalarCurv T / (m : ℝ)) * (kron b j * ricci0 T b j) by intro b j; unfold ricci0; ring,
        ← mul_sum, sum_kron_mul, htr0, mul_zero]
    unfold normSq2
    simp only [sub_mul, sum_sub_distrib, ← sq] at hdiff
    linarith
  have hw_exp : normSq4 (weyl T) =
      normSq4 (curv T)
        + α ^ 2 * normSq4 (knId (ricci0 T))
        + β ^ 2 * normSq4 (constCurv (m := m))
        - 2 * α * (∑ a, ∑ b, ∑ i, ∑ j, curv T a b i j * knId (ricci0 T) a b i j)
        - 2 * β * (∑ a, ∑ b, ∑ i, ∑ j, curv T a b i j * constCurv a b i j)
        + 2 * α * β * (∑ a, ∑ b, ∑ i, ∑ j, knId (ricci0 T) a b i j * constCurv a b i j) := by
    unfold normSq4
    have hpt : ∀ a b i j : Fin m,
        weyl T a b i j ^ 2 =
          curv T a b i j ^ 2
            + α ^ 2 * knId (ricci0 T) a b i j ^ 2
            + β ^ 2 * constCurv a b i j ^ 2
            - 2 * α * (curv T a b i j * knId (ricci0 T) a b i j)
            - 2 * β * (curv T a b i j * constCurv a b i j)
            + 2 * α * β * (knId (ricci0 T) a b i j * constCurv a b i j) := by
      intros; unfold weyl; dsimp only [α, β]; ring
    simp_rw [hpt]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [inner_knId_sym hsym0 htr0, normSq4_constCurv m, inner_curv_knId hT hsym0,
    hR_ric0, inner_curv_constCurv hT, inner_knId_constCurv htr0] at hw_exp
  have hsc : scalarCurv T ^ 2 = (normSq3 T - normSq1 (traceVec T)) ^ 2 := by
    rw [scalarCurv_eq hT]; ring
  unfold commEnergy
  dsimp only [α, β] at hw_exp
  rw [mul_zero, add_zero] at hw_exp
  rw [hw_exp, ← hsc]
  field_simp
  ring

/-- **Exact Global Identity in Dimension `m = 2`.**
Every symmetric 3-tensor on `ℝ²` satisfies `commEnergy T = (1/2) (‖T‖_F² - ‖h(T)‖²)²`. -/
theorem commEnergy_eq_two {T : Fin 2 → Fin 2 → Fin 2 → ℝ} (hT : IsSym3 T) :
    commEnergy T = (1 / 2 : ℝ) * (normSq3 T - normSq1 (traceVec T)) ^ 2 := by
  unfold commEnergy normSq4 curv normSq3 normSq1 traceVec
  simp only [Fin.sum_univ_two]
  have h010 : T 0 1 0 = T 0 0 1 := (hT.sym23 0 0 1).symm
  have h100 : T 1 0 0 = T 0 0 1 := (hT.sym13 0 0 1).symm
  have h101 : T 1 0 1 = T 0 1 1 := (hT.sym12 0 1 1).symm
  have h110 : T 1 1 0 = T 0 1 1 := (hT.sym13 0 1 1).symm
  simp only [h010, h100, h101, h110]
  ring

private theorem normSq2_nonneg (A : Fin m → Fin m → ℝ) : 0 ≤ normSq2 A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem normSq4_nonneg (R : Fin m → Fin m → Fin m → Fin m → ℝ) : 0 ≤ normSq4 R :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem normSq2_ge_sq_trace (A : Fin m → Fin m → ℝ) :
    (∑ i : Fin m, A i i) ^ 2 ≤ (m : ℝ) * normSq2 A := by
  have hcs : (∑ i : Fin m, A i i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, A i i ^ 2 := by
    simpa [card_univ, Fintype.card_fin] using sq_sum_le_card_mul_sum_sq' (univ : Finset (Fin m)) (fun i => A i i)
  have hdiag : ∑ i : Fin m, A i i ^ 2 ≤ normSq2 A := by
    unfold normSq2
    refine sum_le_sum fun i _ => ?_
    exact single_le_sum (fun j _ => sq_nonneg (A i j)) (mem_univ i)
  exact le_trans hcs (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg m))

private theorem normSq2_ricci0_eq {T : Fin m → Fin m → Fin m → ℝ} (hm : 0 < m) :
    normSq2 (ricci0 T) = normSq2 (ricci T) - scalarCurv T ^ 2 / (m : ℝ) := by
  have hmR : (m : ℝ) ≠ 0 := by positivity
  unfold normSq2 ricci0
  have hpt : ∀ i j : Fin m,
      (ricci T i j - scalarCurv T / (m : ℝ) * kron i j) ^ 2 =
        ricci T i j ^ 2
          - 2 * (scalarCurv T / (m : ℝ)) * (ricci T i j * kron i j)
          + (scalarCurv T / (m : ℝ)) ^ 2 * kron i j ^ 2 := by intros; ring
  simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have htr : ∑ i : Fin m, ∑ j : Fin m, ricci T i j * kron i j = scalarCurv T := by
    unfold scalarCurv
    exact sum_congr rfl fun i _ => by simp_rw [kron_sym i, sum_mul_kron]
  rw [htr, sum_sum_kron_sq m]
  field_simp
  ring

/-- **Global scalar-gap lower bound (`m ≥ 2`).** -/
theorem commEnergy_ge_scalar_gap (hm : 2 ≤ m) {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T) :
    (1 / ((m : ℝ) * ((m : ℝ) - 1))) * (normSq3 T - normSq1 (traceVec T)) ^ 2 ≤ commEnergy T := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · rw [commEnergy_eq_two hT]; norm_num
  · rw [commEnergy_eq_weyl_ricci_scalar hgt hT]
    have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hgt
      linarith
    have hw := normSq4_nonneg (weyl T)
    have hr := normSq2_nonneg (ricci0 T)
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hm2]

/-- **Sharp Gram lower bound for harmonic symmetric 3-tensors (`m ≥ 2`).** -/
theorem harmonic_commEnergy_ge_gram (hm : 2 ≤ m) {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsSym3 T) (hH : IsHarmonic T) :
    (1 / ((m : ℝ) - 1)) * normSq2 (gram T) ≤ commEnergy T := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · rw [commEnergy_eq_two hT]
    have hh0 : normSq1 (traceVec T) = 0 := by
      unfold normSq1; simp [show ∀ t, traceVec T t = 0 from hH]
    rw [hh0, sub_zero]
    -- In `m = 2`, every harmonic symmetric 3-tensor has `gram T = (‖T‖_F² / 2) I₂`.
    have hg : normSq2 (gram T) = (1 / 2 : ℝ) * normSq3 T ^ 2 := by
      have h0 : T 0 0 0 + T 1 1 0 = 0 := by simpa [traceVec, Fin.sum_univ_two] using hH 0
      have h1 : T 0 0 1 + T 1 1 1 = 0 := by simpa [traceVec, Fin.sum_univ_two] using hH 1
      have h010 : T 0 1 0 = T 0 0 1 := (hT.sym23 0 0 1).symm
      have h100 : T 1 0 0 = T 0 0 1 := (hT.sym13 0 0 1).symm
      have h101 : T 1 0 1 = T 0 1 1 := (hT.sym12 0 1 1).symm
      have h110 : T 1 1 0 = T 0 1 1 := (hT.sym13 0 1 1).symm
      have h0' : T 0 1 1 = -T 0 0 0 := by linarith
      have h1' : T 1 1 1 = -T 0 0 1 := by linarith
      unfold normSq2 gram normSq3
      simp only [Fin.sum_univ_two, h010, h100, h101, h110, h0', h1']
      ring
    rw [hg]; norm_num
  · have hm0 : 0 < m := by omega
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hgt
    rw [commEnergy_eq_weyl_ricci_scalar hgt hT, normSq2_ricci0_eq hm0,
      scalarCurv_eq_neg_normSq3 hT hH]
    have hric2 : normSq2 (ricci T) = normSq2 (gram T) := by
      unfold normSq2
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ricci_eq_neg_gram hT hH, neg_sq]
    have hh0 : normSq1 (traceVec T) = 0 := by
      unfold normSq1; simp [show ∀ t, traceVec T t = 0 from hH]
    rw [hric2, hh0, sub_zero, neg_sq]
    have hcs : normSq3 T ^ 2 ≤ (m : ℝ) * normSq2 (gram T) := by
      rw [← trace_gram hT]; exact normSq2_ge_sq_trace (gram T)
    have hw : 0 ≤ normSq4 (weyl T) := normSq4_nonneg _
    have hm0' : (m : ℝ) ≠ 0 := by linarith
    have hm1' : (m : ℝ) - 1 ≠ 0 := by linarith
    have hm2' : (m : ℝ) - 2 ≠ 0 := by linarith
    rw [← sub_nonneg]
    have halg :
        (1 / 2 : ℝ) * normSq4 (weyl T)
          + 2 / ((m : ℝ) - 2) * (normSq2 (gram T) - normSq3 T ^ 2 / (m : ℝ))
          + 1 / ((m : ℝ) * ((m : ℝ) - 1)) * normSq3 T ^ 2
          - 1 / ((m : ℝ) - 1) * normSq2 (gram T) =
        (1 / 2 : ℝ) * normSq4 (weyl T)
          + ((m : ℝ) * normSq2 (gram T) - normSq3 T ^ 2) / (((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
      field_simp [hm0', hm1', hm2']; ring
    rw [halg]
    exact add_nonneg (by linarith) (div_nonneg (by linarith) (by nlinarith))

/-- **Sharp tetrahedron contraction bound (`m ≥ 2`, harmonic `T`).** -/
theorem harmonic_tet_le_gram (hm : 2 ≤ m) {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsSym3 T) (hH : IsHarmonic T) :
    tetContraction T ≤ (((m : ℝ) - 2) / ((m : ℝ) - 1)) * normSq2 (gram T) := by
  have h := harmonic_commEnergy_ge_gram hm hT hH
  rw [commEnergy_eq_gram_sub_tet hT] at h
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have : (((m : ℝ) - 2) / ((m : ℝ) - 1)) = 1 - 1 / ((m : ℝ) - 1) := by field_simp; ring
  rw [this]
  linarith

/-- **Sharp universal harmonic associativity floor (`m ≥ 2`).**
Every harmonic symmetric 3-tensor on `ℝ^m` satisfies
`commEnergy T ≥ (1 / (m * (m - 1))) * ‖T‖_F⁴`. -/
theorem harmonic_commEnergy_ge_norm (hm : 2 ≤ m) {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsSym3 T) (hH : IsHarmonic T) :
    (1 / ((m : ℝ) * ((m : ℝ) - 1))) * normSq3 T ^ 2 ≤ commEnergy T := by
  have h := commEnergy_ge_scalar_gap hm hT
  have hh0 : normSq1 (traceVec T) = 0 := by
      unfold normSq1; simp [show ∀ t, traceVec T t = 0 from hH]
  rwa [hh0, sub_zero] at h

private theorem sum_eq_zero_of_sq_eq_zero {α : Type*} [Fintype α] {f : α → ℝ}
    (h : ∑ x : α, f x ^ 2 = 0) (x : α) : f x = 0 := by
  have hx : f x ^ 2 = 0 := (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (f y)).mp h x (mem_univ x)
  exact sq_eq_zero_iff.mp hx

/-- **Constant-curvature characterization of equality (`m ≥ 2`, harmonic `T`).**
Equality `commEnergy T = (1 / (m * (m - 1))) * ‖T‖_F⁴` holds if and only if
`[M_a, M_b]_{i, j} = -(‖T‖_F² / (m * (m - 1))) * (δ_{ai} δ_{bj} - δ_{aj} δ_{bi})`. -/
theorem harmonic_commEnergy_eq_iff (hm : 2 ≤ m) {T : Fin m → Fin m → Fin m → ℝ}
    (hT : IsSym3 T) (hH : IsHarmonic T) :
    commEnergy T = (1 / ((m : ℝ) * ((m : ℝ) - 1))) * normSq3 T ^ 2 ↔
      ∀ a b i j : Fin m,
        curv T a b i j = -(normSq3 T / ((m : ℝ) * ((m : ℝ) - 1))) * constCurv a b i j := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · intro heq a b i j
    rcases eq_or_lt_of_le hm with rfl | hgt
    · have h0 : T 0 0 0 + T 1 1 0 = 0 := by simpa [traceVec, Fin.sum_univ_two] using hH 0
      have h1 : T 0 0 1 + T 1 1 1 = 0 := by simpa [traceVec, Fin.sum_univ_two] using hH 1
      have h010 : T 0 1 0 = T 0 0 1 := (hT.sym23 0 0 1).symm
      have h100 : T 1 0 0 = T 0 0 1 := (hT.sym13 0 0 1).symm
      have h101 : T 1 0 1 = T 0 1 1 := (hT.sym12 0 1 1).symm
      have h110 : T 1 1 0 = T 0 1 1 := (hT.sym13 0 1 1).symm
      have h0' : T 0 1 1 = -T 0 0 0 := by linarith
      have h1' : T 1 1 1 = -T 0 0 1 := by linarith
      fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
        simp [curv, constCurv, kron, normSq3, Fin.sum_univ_two, h010, h100, h101, h110, h0', h1'] <;>
        ring
    · have hdecomp := commEnergy_eq_weyl_ricci_scalar hgt hT
      have hh0 : normSq1 (traceVec T) = 0 := by
        unfold normSq1; simp [show ∀ t, traceVec T t = 0 from hH]
      rw [hh0, sub_zero, heq] at hdecomp
      have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by
        have : (3 : ℝ) ≤ m := by exact_mod_cast hgt
        linarith
      have hw0 : normSq4 (weyl T) = 0 := by
        have := normSq4_nonneg (weyl T)
        have := normSq2_nonneg (ricci0 T)
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hm2]
      have hr0 : normSq2 (ricci0 T) = 0 := by
        have := normSq2_nonneg (ricci0 T)
        have hpos : (0 : ℝ) < 2 / ((m : ℝ) - 2) := div_pos (by norm_num) hm2
        nlinarith
      have hric0_pt : ∀ p q : Fin m, ricci0 T p q = 0 := by
        intro p q
        have hp : ∑ y : Fin m, ricci0 T p y ^ 2 = 0 :=
          (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _).mp hr0 p (mem_univ p)
        exact sum_eq_zero_of_sq_eq_zero hp q
      have hkn0 : knId (ricci0 T) a b i j = 0 := by
        unfold knId; simp [hric0_pt]
      have hw_pt : weyl T a b i j = 0 := by
        have h1 := (sum_eq_zero_iff_of_nonneg fun x _ =>
          sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).mp hw0 a (mem_univ a)
        have h2 := (sum_eq_zero_iff_of_nonneg fun x _ =>
          sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).mp h1 b (mem_univ b)
        have h3 := (sum_eq_zero_iff_of_nonneg fun x _ =>
          sum_nonneg fun _ _ => sq_nonneg _).mp h2 i (mem_univ i)
        exact sum_eq_zero_of_sq_eq_zero h3 j
      unfold weyl at hw_pt
      rw [hkn0, mul_zero, sub_zero, scalarCurv_eq_neg_normSq3 hT hH] at hw_pt
      have hneg : -normSq3 T / ((m : ℝ) * ((m : ℝ) - 1)) = -(normSq3 T / ((m : ℝ) * ((m : ℝ) - 1))) :=
        neg_div _ _
      rw [hneg] at hw_pt
      linarith
  · intro hcurv
    unfold commEnergy normSq4
    simp_rw [hcurv, mul_pow, ← mul_sum]
    change (1 / 2 : ℝ) * ((-(normSq3 T / ((m : ℝ) * ((m : ℝ) - 1)))) ^ 2 * normSq4 (constCurv (m := m))) = _
    rw [normSq4_constCurv m]
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp

/-- **Sharp trace-to-norm inequality for symmetric 3-tensors (`m ≥ 1`).**
Every symmetric 3-tensor satisfies `‖h(T)‖² ≤ ((m + 2) / 3) * ‖T‖_F²`. -/
theorem normSq1_traceVec_le (m : ℕ) {T : Fin m → Fin m → Fin m → ℝ} (hT : IsSym3 T) :
    normSq1 (traceVec T) ≤ (((m : ℝ) + 2) / 3) * normSq3 T := by
  have hpt : ∀ t : Fin m,
      traceVec T t ^ 2 ≤ (((m : ℝ) + 2) / 3) * (T t t t ^ 2 + 3 * ∑ a ∈ univ.erase t, T a a t ^ 2) := by
    intro t
    have hsplit : traceVec T t = T t t t + ∑ a ∈ univ.erase t, T a a t := by
      unfold traceVec
      rw [← add_sum_erase _ _ (mem_univ t)]
    have hcs : (∑ a ∈ univ.erase t, T a a t) ^ 2 ≤
        ((m - 1 : ℕ) : ℝ) * ∑ a ∈ univ.erase t, T a a t ^ 2 := by
      simpa [card_erase_of_mem (mem_univ t), card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq' (univ.erase t) (fun a => T a a t)
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have : 1 ≤ m := Fin.pos t
      exact Nat.cast_sub this
    rw [hcast] at hcs
    have hnn : 0 ≤ ∑ a ∈ univ.erase t, T a a t ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [hsplit]
    have hquad : 0 ≤ ((m : ℝ) - 1) * T t t t ^ 2 - 2 * 3 * T t t t * (∑ a ∈ univ.erase t, T a a t)
        + 9 * ∑ a ∈ univ.erase t, T a a t ^ 2 := by
      by_cases hm1 : m = 1
      · subst hm1
        fin_cases t
        simp
      · have hpos : (0 : ℝ) < (m : ℝ) - 1 := by
          have h2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by have := Fin.pos t; omega)
          linarith
        have hsq : 0 ≤ (((m : ℝ) - 1) * T t t t - 3 * ∑ a ∈ univ.erase t, T a a t) ^ 2 := sq_nonneg _
        nlinarith
    linarith
  have hsum_bound : ∑ t : Fin m, (T t t t ^ 2 + 3 * ∑ a ∈ univ.erase t, T a a t ^ 2) ≤ normSq3 T := by
    -- Count disjoint orbit positions inside `normSq3 T`.
    let diag := ∑ t : Fin m, T t t t ^ 2
    let p1 := ∑ t : Fin m, ∑ a ∈ univ.erase t, T a a t ^ 2
    let p2 := ∑ t : Fin m, ∑ a ∈ univ.erase t, T a t a ^ 2
    let p3 := ∑ t : Fin m, ∑ a ∈ univ.erase t, T t a a ^ 2
    have hp12 : p2 = p1 := sum_congr rfl fun t _ => sum_congr rfl fun a _ => by rw [hT.sym23 a t a]
    have hp13 : p3 = p1 := sum_congr rfl fun t _ => sum_congr rfl fun a _ => by rw [hT.sym13 t a a]
    have hle : diag + p1 + p2 + p3 ≤ normSq3 T := by
      have hdecomp : normSq3 T =
          ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, T a b c ^ 2 := rfl
      rw [hdecomp]
      have hinner : ∀ a b : Fin m,
          (if a = b then T a a a ^ 2 + ∑ c ∈ univ.erase a, T a a c ^ 2
           else T a b a ^ 2 + T a b b ^ 2) ≤ ∑ c : Fin m, T a b c ^ 2 := by
        intro a b
        by_cases hab : a = b
        · subst hab; simp only [↓reduceIte]; exact le_of_eq (add_sum_erase _ _ (mem_univ a))
        · simp only [hab, ↓reduceIte]
          have hpair : ({a, b} : Finset (Fin m)) ⊆ univ := subset_univ _
          have := sum_le_sum_of_subset_of_nonneg hpair fun c _ _ => sq_nonneg (T a b c)
          rwa [sum_pair hab] at this
      have htot := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => hinner a b
      have hlhs : ∑ a : Fin m, ∑ b : Fin m,
          (if a = b then T a a a ^ 2 + ∑ c ∈ univ.erase a, T a a c ^ 2
           else T a b a ^ 2 + T a b b ^ 2) = diag + p1 + p2 + p3 := by
        have hstep : ∀ a : Fin m,
            ∑ b : Fin m, (if a = b then T a a a ^ 2 + ∑ c ∈ univ.erase a, T a a c ^ 2
              else T a b a ^ 2 + T a b b ^ 2) =
            T a a a ^ 2 + (∑ c ∈ univ.erase a, T a a c ^ 2) +
              (∑ b ∈ univ.erase a, T a b a ^ 2) + (∑ b ∈ univ.erase a, T a b b ^ 2) := by
          intro a
          rw [← add_sum_erase _ _ (mem_univ a)]
          simp only [↓reduceIte]
          have : ∑ b ∈ univ.erase a,
              (if a = b then T a a a ^ 2 + ∑ c ∈ univ.erase a, T a a c ^ 2
               else T a b a ^ 2 + T a b b ^ 2) =
              ∑ b ∈ univ.erase a, (T a b a ^ 2 + T a b b ^ 2) :=
            sum_congr rfl fun b hb => by simp [(mem_erase.mp hb).1.symm]
          rw [this, sum_add_distrib]
          ring
        simp_rw [hstep, sum_add_distrib]
        have swap_erase : ∀ f : Fin m → Fin m → ℝ,
            ∑ a : Fin m, ∑ b ∈ univ.erase a, f a b = ∑ b : Fin m, ∑ a ∈ univ.erase b, f a b := by
          intro f
          simp_rw [sum_erase_eq_sub (mem_univ _), sum_sub_distrib]
          rw [sum_comm]
        have heq1 : ∑ a : Fin m, ∑ c ∈ univ.erase a, T a a c ^ 2 = p1 :=
          swap_erase (fun a c => T a a c ^ 2)
        have heq2 : ∑ a : Fin m, ∑ b ∈ univ.erase a, T a b a ^ 2 = p2 :=
          swap_erase (fun a b => T a b a ^ 2)
        have heq3 : ∑ a : Fin m, ∑ b ∈ univ.erase a, T a b b ^ 2 = p3 := rfl
        rw [heq1, heq2, heq3]
      linarith
    simp_rw [sum_add_distrib, ← mul_sum]
    change diag + 3 * p1 ≤ normSq3 T
    linarith
  calc
    normSq1 (traceVec T) = ∑ t : Fin m, traceVec T t ^ 2 := rfl
    _ ≤ ∑ t : Fin m, (((m : ℝ) + 2) / 3) * (T t t t ^ 2 + 3 * ∑ a ∈ univ.erase t, T a a t ^ 2) :=
        sum_le_sum fun t _ => hpt t
    _ = (((m : ℝ) + 2) / 3) * ∑ t : Fin m, (T t t t ^ 2 + 3 * ∑ a ∈ univ.erase t, T a a t ^ 2) :=
        (mul_sum _ _ _).symm
    _ ≤ (((m : ℝ) + 2) / 3) * normSq3 T := mul_le_mul_of_nonneg_left hsum_bound (by positivity)

/-- **Complete range on `Sym³(ℝ²)`:** `0 ≤ commEnergy T ≤ (1/2) ‖T‖_F⁴`, and on the negative
scalar-gap sector (`‖h‖² ≥ ‖T‖_F²`), `commEnergy T ≤ (1/18) ‖T‖_F⁴`. -/
theorem m2_commEnergy_bounds {T : Fin 2 → Fin 2 → Fin 2 → ℝ} (hT : IsSym3 T) :
    0 ≤ commEnergy T ∧
    commEnergy T ≤ (1 / 2 : ℝ) * normSq3 T ^ 2 ∧
    (normSq3 T ≤ normSq1 (traceVec T) → commEnergy T ≤ (1 / 18 : ℝ) * normSq3 T ^ 2) := by
  have htr := normSq1_traceVec_le 2 hT
  have hn0 : 0 ≤ normSq1 (traceVec T) := sum_nonneg fun _ _ => sq_nonneg _
  have ht0 : 0 ≤ normSq3 T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [commEnergy_eq_two hT]
  norm_num at htr
  refine ⟨by positivity, by nlinarith, fun hge => by nlinarith⟩

end HarmonicCubic
