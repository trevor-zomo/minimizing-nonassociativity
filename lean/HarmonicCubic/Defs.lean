import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Symmetric 3-Tensors and Their Associator Curvature Tensor

For a totally symmetric 3-tensor `T : Fin m → Fin m → Fin m → ℝ`, view its slices
`(M_a)_{i, j} = T a i j` as the multiplication matrices of a metrized commutative algebra
on `ℝ^m`. The commutator `curv T a b i j = [M_a, M_b]_{i, j}` is an algebraic Riemann
curvature tensor with Ricci contraction `M_h - G` (where `h_t = ∑_a T a a t` is the
trace vector and `G_{b, j} = ∑_{a, t} T b a t * T a t j` is the flattening Gram matrix)
and scalar curvature `‖h‖² - ‖T‖_F²`.
-/

namespace HarmonicCubic

open Finset

/-- Total symmetry of a 3-tensor on `Fin m`. -/
structure IsSym3 {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) : Prop where
  sym12 : ∀ a b c, T a b c = T b a c
  sym23 : ∀ a b c, T a b c = T a c b

namespace IsSym3

variable {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ}

theorem sym13 (hT : IsSym3 T) (a b c : Fin m) : T a b c = T c b a := by
  rw [hT.sym12 a b c, hT.sym23 b a c, hT.sym12 b c a]

theorem cyc (hT : IsSym3 T) (a b c : Fin m) : T a b c = T b c a := by
  rw [hT.sym12 a b c, hT.sym23 b a c]

end IsSym3

/-- Kronecker delta as a real number. -/
def kron {m : ℕ} (i j : Fin m) : ℝ :=
  if i = j then 1 else 0

theorem kron_sym {m : ℕ} (i j : Fin m) : kron i j = kron j i := by
  simp [kron, eq_comm]

theorem kron_self {m : ℕ} (i : Fin m) : kron i i = 1 := by
  simp [kron]

theorem sum_kron_mul {m : ℕ} (i : Fin m) (f : Fin m → ℝ) :
    ∑ j : Fin m, kron i j * f j = f i := by
  simp [kron]

theorem sum_mul_kron {m : ℕ} (i : Fin m) (f : Fin m → ℝ) :
    ∑ j : Fin m, f j * kron j i = f i := by
  simp [kron]

theorem sum_kron_sq {m : ℕ} (i : Fin m) :
    ∑ j : Fin m, kron i j ^ 2 = 1 := by
  simp [kron]

theorem sum_sum_kron_sq (m : ℕ) :
    ∑ i : Fin m, ∑ j : Fin m, kron i j ^ 2 = (m : ℝ) := by
  simp [sum_kron_sq]

/-- Trace vector `h_t = ∑_a T_{a, a, t}` (vanishes iff the cubic form `∑ T_{ijk} x_i x_j x_k` is harmonic). -/
def traceVec {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (t : Fin m) : ℝ :=
  ∑ a : Fin m, T a a t

/-- Harmonicity of a symmetric 3-tensor: identically zero trace vector. -/
def IsHarmonic {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) : Prop :=
  ∀ t : Fin m, traceVec T t = 0

/-- Squared Euclidean norm of a vector on `Fin m`. -/
def normSq1 {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, v i ^ 2

/-- Squared Frobenius norm of a 2-tensor on `Fin m`. -/
def normSq2 {m : ℕ} (A : Fin m → Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, A i j ^ 2

/-- Squared Frobenius norm of a 3-tensor on `Fin m`. -/
def normSq3 {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, T a b c ^ 2

/-- Squared Frobenius norm of a 4-tensor on `Fin m`. -/
def normSq4 {m : ℕ} (R : Fin m → Fin m → Fin m → Fin m → ℝ) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m, R a b i j ^ 2

/-- Flattening Gram matrix `G(T)_{b, j} = (∑_a M_a²)_{b, j} = ∑_{a, t} T_{b, a, t} T_{a, t, j}`. -/
def gram {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (b j : Fin m) : ℝ :=
  ∑ a : Fin m, ∑ t : Fin m, T b a t * T a t j

/-- Multiplication slice along the trace vector `(M_h)_{b, j} = ∑_t h_t T_{t, b, j}`. -/
def traceMul {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (b j : Fin m) : ℝ :=
  ∑ t : Fin m, traceVec T t * T t b j

/-- Associator curvature 4-tensor `R_{a, b, i, j} = [M_a, M_b]_{i, j}`. -/
def curv {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (a b i j : Fin m) : ℝ :=
  ∑ t : Fin m, (T a i t * T b t j - T b i t * T a t j)

/-- Non-associativity / commutator energy `L(T) = (1/2) ∑_{a, b} ‖[M_a, M_b]‖_F²`. -/
noncomputable def commEnergy {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * normSq4 (curv T)

/-- Tetrahedron (`K_4`) quartic contraction `∑_{a, b} tr(M_a M_b M_a M_b)`. -/
def tetContraction {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m,
    (∑ t : Fin m, T a i t * T b t j) * (∑ u : Fin m, T b i u * T a u j)

/-- Ricci contraction `Ric_{b, j} = ∑_a R_{a, b, a, j}`. -/
def ricci {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (b j : Fin m) : ℝ :=
  ∑ a : Fin m, curv T a b a j

/-- Scalar curvature `s = ∑_b Ric_{b, b}`. -/
def scalarCurv {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) : ℝ :=
  ∑ b : Fin m, ricci T b b

/-- Traceless Ricci tensor `Ric₀ = Ric - (s / m) I`. -/
noncomputable def ricci0 {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (b j : Fin m) : ℝ :=
  ricci T b j - (scalarCurv T / (m : ℝ)) * kron b j

/-- Kulkarni–Nomizu product of a symmetric matrix `A` with the identity matrix `I`. -/
def knId {m : ℕ} (A : Fin m → Fin m → ℝ) (a b i j : Fin m) : ℝ :=
  A a i * kron b j - A a j * kron b i + kron a i * A b j - kron a j * A b i

/-- Constant-curvature model tensor `R₁(a, b, i, j) = δ_{ai} δ_{bj} - δ_{aj} δ_{bi}`. -/
def constCurv {m : ℕ} (a b i j : Fin m) : ℝ :=
  kron a i * kron b j - kron a j * kron b i

/-- Algebraic Weyl curvature tensor of `curv T` (for `m ≥ 3`). -/
noncomputable def weyl {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (a b i j : Fin m) : ℝ :=
  curv T a b i j
    - (1 / ((m : ℝ) - 2)) * knId (ricci0 T) a b i j
    - (scalarCurv T / ((m : ℝ) * ((m : ℝ) - 1))) * constCurv a b i j

/-! ### Basic curvature symmetries and contractions -/

variable {m : ℕ} {T : Fin m → Fin m → Fin m → ℝ}

theorem gram_sym (hT : IsSym3 T) (b j : Fin m) : gram T b j = gram T j b := by
  unfold gram
  refine sum_congr rfl fun a _ => sum_congr rfl fun t _ => ?_
  rw [hT.cyc b a t, hT.sym13 a t j, hT.sym23 j t a, mul_comm]

theorem trace_gram (hT : IsSym3 T) : ∑ b : Fin m, gram T b b = normSq3 T := by
  unfold gram normSq3
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => sum_congr rfl fun t _ => ?_
  rw [hT.sym13 a t b, hT.sym23 b t a, sq]

theorem traceMul_sym (hT : IsSym3 T) (b j : Fin m) : traceMul T b j = traceMul T j b := by
  unfold traceMul
  exact sum_congr rfl fun t _ => by rw [hT.sym23 t b j]

theorem trace_traceMul (hT : IsSym3 T) : ∑ b : Fin m, traceMul T b b = normSq1 (traceVec T) := by
  unfold traceMul normSq1
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, sq]
  congr 1
  unfold traceVec
  exact sum_congr rfl fun b _ => hT.cyc t b b

theorem curv_skew_left (a b i j : Fin m) : curv T b a i j = -curv T a b i j := by
  unfold curv
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun t _ => by ring

theorem curv_skew_right (hT : IsSym3 T) (a b i j : Fin m) : curv T a b j i = -curv T a b i j := by
  unfold curv
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun t _ => ?_
  have h1 : T a j t = T a t j := hT.sym23 a j t
  have h2 : T b t i = T b i t := hT.sym23 b t i
  have h3 : T b j t = T b t j := hT.sym23 b j t
  have h4 : T a t i = T a i t := hT.sym23 a t i
  rw [h1, h2, h3, h4]
  ring

theorem curv_pair_sym (hT : IsSym3 T) (a b i j : Fin m) : curv T i j a b = curv T a b i j := by
  unfold curv
  refine sum_congr rfl fun t _ => ?_
  rw [hT.sym12 i a t, hT.sym13 j t b, hT.sym12 j a t, hT.sym13 i t b, hT.sym23 a j t, hT.sym23 b t i]
  ring

theorem curv_bianchi (hT : IsSym3 T) (a b i j : Fin m) :
    curv T a b i j + curv T b i a j + curv T i a b j = 0 := by
  unfold curv
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun t _ => ?_
  rw [hT.sym12 b a t, hT.sym12 i b t, hT.sym12 i a t]
  ring

theorem ricci_eq (hT : IsSym3 T) (b j : Fin m) : ricci T b j = traceMul T b j - gram T b j := by
  unfold ricci curv traceMul gram traceVec
  simp_rw [sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [hT.sym12 t b j, sum_mul]

theorem ricci_sym (hT : IsSym3 T) (b j : Fin m) : ricci T b j = ricci T j b := by
  rw [ricci_eq hT, ricci_eq hT, traceMul_sym hT, gram_sym hT]

theorem ricci_eq_neg_gram (hT : IsSym3 T) (hH : IsHarmonic T) (b j : Fin m) :
    ricci T b j = -gram T b j := by
  rw [ricci_eq hT]
  have h0 : traceMul T b j = 0 := sum_eq_zero fun t _ => by rw [hH t, zero_mul]
  rw [h0, zero_sub]

theorem scalarCurv_eq (hT : IsSym3 T) :
    scalarCurv T = normSq1 (traceVec T) - normSq3 T := by
  unfold scalarCurv
  simp_rw [ricci_eq hT, sum_sub_distrib]
  rw [trace_traceMul hT, trace_gram hT]

theorem scalarCurv_eq_neg_normSq3 (hT : IsSym3 T) (hH : IsHarmonic T) :
    scalarCurv T = -normSq3 T := by
  rw [scalarCurv_eq hT]
  have h0 : normSq1 (traceVec T) = 0 := sum_eq_zero fun t _ => by rw [hH t]; norm_num
  rw [h0, zero_sub]

theorem commEnergy_eq_gram_sub_tet (hT : IsSym3 T) :
    commEnergy T = normSq2 (gram T) - tetContraction T := by
  have hterm : ∀ a b i j : Fin m,
      curv T a b i j ^ 2 =
        (∑ t : Fin m, T a i t * T b t j) ^ 2 +
        (∑ t : Fin m, T b i t * T a t j) ^ 2 -
        2 * ((∑ t : Fin m, T a i t * T b t j) * (∑ u : Fin m, T b i u * T a u j)) := by
    intro a b i j
    have : curv T a b i j = (∑ t : Fin m, T a i t * T b t j) - (∑ t : Fin m, T b i t * T a t j) :=
      sum_sub_distrib _ _
    rw [this]
    ring
  have hsq : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m,
      (∑ t : Fin m, T a i t * T b t j) ^ 2 = normSq2 (gram T) := by
    simp_rw [sq, sum_mul, mul_sum]
    calc
      ∑ a, ∑ b, ∑ i, ∑ j, ∑ t, ∑ u, T a i t * T b t j * (T a i u * T b u j)
          = ∑ t, ∑ u, (∑ a, ∑ i, T t a i * T a i u) * (∑ b, ∑ j, T u b j * T b j t) := by
            simp_rw [sum_mul, mul_sum]
            have hswap : ∀ f : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → ℝ,
                ∑ a, ∑ b, ∑ i, ∑ j, ∑ t, ∑ u, f a b i j t u =
                ∑ t, ∑ u, ∑ a, ∑ i, ∑ b, ∑ j, f a b i j t u := fun f => by
              simp_rw [← sum_product']
              refine sum_nbij (fun p => (p.2.2.2.2.1, p.2.2.2.2.2, p.1, p.2.2.1, p.2.1, p.2.2.2.1))
                (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
              · intro x _ y _ h
                simp only [Prod.mk.injEq] at h
                obtain ⟨h5, h6, h1, h3, h2, h4⟩ := h
                ext <;> simp [h1, h2, h3, h4, h5, h6]
              · intro y _
                refine ⟨(y.2.2.1, y.2.2.2.2.1, y.2.2.2.1, y.2.2.2.2.2, y.1, y.2.1), mem_univ _, rfl⟩
            exact (hswap _).trans <| sum_congr rfl fun t _ => sum_congr rfl fun u _ =>
              sum_congr rfl fun a _ => sum_congr rfl fun i _ =>
                sum_congr rfl fun b _ => sum_congr rfl fun j _ => by
                  rw [hT.sym13 t a i, hT.sym12 i a t, hT.sym13 u b j, hT.sym12 j b u,
                    hT.sym23 b j u, hT.sym23 b j t]
                  ring
      _ = normSq2 (gram T) := by
            unfold normSq2
            refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
            change gram T t u * gram T u t = gram T t u ^ 2
            rw [gram_sym hT u t, sq]
  have hsq2 : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m,
      (∑ t : Fin m, T b i t * T a t j) ^ 2 = normSq2 (gram T) := by
    rw [sum_comm]
    exact hsq
  unfold commEnergy normSq4 tetContraction
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [hsq, hsq2]
  ring

end HarmonicCubic
