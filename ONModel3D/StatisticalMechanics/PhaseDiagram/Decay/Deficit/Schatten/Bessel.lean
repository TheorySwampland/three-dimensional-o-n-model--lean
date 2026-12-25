module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Norm
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.MeanInequalities

/-! Systems with Bessel's inequality and the spectral decomposition of a symmetric
matrix, the background of the Schatten norms in positive/dominance.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {ι κ m n : Type} [Fintype ι] [Fintype κ] [Fintype m] [Fintype n] {p q K : ℝ}

/-- A family satisfies Bessel's inequality. -/
def Bessel (u : ι → m → ℝ) : Prop := ∀ x : m → ℝ, ∑ i, (u i ⬝ᵥ x)^2 ≤ x ⬝ᵥ x

theorem Bessel.self_le {u : ι → m → ℝ} (h : Bessel u) (i : ι) : u i ⬝ᵥ u i ≤ 1 := by
  have h1 := (single_le_sum (f := fun j => (u j ⬝ᵥ u i)^2) (fun j _ => sq_nonneg _)
    (mem_univ i)).trans (h (u i))
  by_contra! h2
  nlinarith

theorem dotProduct_self_nonneg' (x : m → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

/-- Orthogonal vectors of length at most one satisfy Bessel's inequality. -/
theorem bessel_of_orthogonal {u : ι → m → ℝ} (h : ∀ i j, i ≠ j → u i ⬝ᵥ u j = 0)
    (h1 : ∀ i, u i ⬝ᵥ u i ≤ 1) : Bessel u := fun x => by
  have h2 := dotProduct_self_nonneg' (x - ∑ i, (u i ⬝ᵥ x) • u i)
  have h3 (i : ι) : u i ⬝ᵥ ∑ j, (u j ⬝ᵥ x) • u j = (u i ⬝ᵥ x) * (u i ⬝ᵥ u i) := by
    rw [dotProduct_sum, sum_eq_single i]
    · rw [dotProduct_smul, smul_eq_mul]
    · intro j _ hj
      rw [dotProduct_smul, h i j (Ne.symm hj), smul_zero]
    · simp
  have h4 : (∑ i, (u i ⬝ᵥ x) • u i) ⬝ᵥ x = ∑ i, (u i ⬝ᵥ x)^2 := by
    rw [sum_dotProduct]
    exact sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul, sq]
  have h5 : (∑ i, (u i ⬝ᵥ x) • u i) ⬝ᵥ (∑ i, (u i ⬝ᵥ x) • u i) ≤ ∑ i, (u i ⬝ᵥ x)^2 := by
    rw [sum_dotProduct]
    refine sum_le_sum fun i _ => ?_
    rw [smul_dotProduct, h3, smul_eq_mul]
    nlinarith [h1 i, sq_nonneg (u i ⬝ᵥ x)]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm x (∑ i, _), h4] at h2
  linarith

/-- Averages with substochastic weights do not increase sums of powers. -/
theorem sum_average_rpow_le (hp : 1 ≤ p) {W : ι → κ → ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (hr : ∀ i, ∑ j, W i j ≤ 1) (hc : ∀ j, ∑ i, W i j ≤ 1) {c : κ → ℝ} (h0 : ∀ j, 0 ≤ c j) :
    ∑ i, (∑ j, W i j * c j) ^ p ≤ ∑ j, c j ^ p := by
  have hp0 : 0 < p := by linarith
  have h1 (i : ι) : (∑ j, W i j * c j) ^ p ≤ ∑ j, W i j * c j ^ p := by
    have h := (convexOn_rpow hp).map_add_sum_le (t := univ) (w := W i) (p := c)
      (v := 1 - ∑ j, W i j) (q := 0) (fun j _ => hW i j) (by ring) (fun j _ => h0 j)
      (by linarith [hr i]) (Set.mem_Ici.mpr le_rfl)
    simpa [Real.zero_rpow hp0.ne'] using h
  calc _ ≤ ∑ i, ∑ j, W i j * c j ^ p := sum_le_sum fun i _ => h1 i
    _ = ∑ j, (∑ i, W i j) * c j ^ p := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (sum_mul _ _ _).symm
    _ ≤ _ := sum_le_sum fun j _ =>
      mul_le_of_le_one_left (Real.rpow_nonneg (h0 j) _) (hc j)

/-- The diagonal of a matrix between two systems is dominated by its coefficients. -/
theorem sum_pairing_rpow_le (hp : 1 ≤ p) {u : ι → m → ℝ} {v : ι → n → ℝ} {x : κ → m → ℝ}
    {y : κ → n → ℝ} (hu : Bessel u) (hv : Bessel v) (hx : Bessel x) (hy : Bessel y)
    {c : κ → ℝ} (h0 : ∀ j, 0 ≤ c j) :
    ∑ i, |u i ⬝ᵥ (∑ j, c j • vecMulVec (x j) (y j)) *ᵥ v i| ^ p ≤ ∑ j, c j ^ p := by
  have hp0 : 0 ≤ p := by linarith
  let W : ι → κ → ℝ := fun i j => ((x j ⬝ᵥ u i)^2 + (y j ⬝ᵥ v i)^2)/2
  refine (sum_le_sum fun i _ => ?_).trans (sum_average_rpow_le hp (W := W)
    (fun i j => by positivity) (fun i => ?_) (fun j => ?_) h0)
  · refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0
    rw [sum_mulVec, dotProduct_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have h : u i ⬝ᵥ (c j • vecMulVec (x j) (y j)) *ᵥ v i =
        c j * ((x j ⬝ᵥ u i) * (y j ⬝ᵥ v i)) := by
      rw [smul_mulVec, dotProduct_smul, vecMulVec_mulVec, dotProduct_smul,
        dotProduct_comm (u i)]
      simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [h, abs_mul, abs_of_nonneg (h0 j), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (h0 j)
    have h' : W i j = (|x j ⬝ᵥ u i|^2 + |y j ⬝ᵥ v i|^2)/2 := by simp only [W, sq_abs]
    rw [abs_mul, h']
    nlinarith [sq_nonneg (|x j ⬝ᵥ u i| - |y j ⬝ᵥ v i|)]
  · rw [← sum_div, sum_add_distrib]
    linarith [hx (u i), hy (v i), hu.self_le i, hv.self_le i]
  · rw [← sum_div, sum_add_distrib]
    have h1 := hu (x j)
    have h2 := hv (y j)
    simp only [dotProduct_comm (u _), dotProduct_comm (v _)] at h1 h2
    linarith [hx.self_le j, hy.self_le j]

section Spectrum

variable [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)

/-- The eigenvectors of a symmetric matrix. -/
def eigenvector (i : n) : n → ℝ := (hA.eigenvectorBasis i).ofLp

theorem mulVec_eigenvector (i : n) :
    A *ᵥ eigenvector hA i = hA.eigenvalues i • eigenvector hA i :=
  hA.mulVec_eigenvectorBasis i

theorem eigenvector_dot (i j : n) :
    eigenvector hA i ⬝ᵥ eigenvector hA j = if i = j then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) j i
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [eigenvector, eq_comm] using h

theorem bessel_eigenvector : Bessel (eigenvector hA) :=
  bessel_of_orthogonal (fun i j h => by rw [eigenvector_dot, ite_eq_right h])
    fun i => by rw [eigenvector_dot, ite_eq_left rfl]

theorem sum_eigenvector : ∑ i, vecMulVec (eigenvector hA i) (eigenvector hA i) = 1 := by
  let V : Matrix n n ℝ := Matrix.of fun i => eigenvector hA i
  have h1 : V * Vᵀ = 1 := by
    ext i j
    rw [Matrix.one_apply, ← eigenvector_dot hA i j, Matrix.mul_apply]
    rfl
  have h2 := mul_eq_one_comm.mp h1
  rw [← h2]
  ext a b
  rw [Matrix.sum_apply, Matrix.mul_apply]
  rfl

omit [Fintype m] in
theorem eq_sum_eigenvector (M : Matrix m n ℝ) :
    M = ∑ i, vecMulVec (M *ᵥ eigenvector hA i) (eigenvector hA i) := by
  conv_lhs => rw [← Matrix.mul_one M, ← sum_eigenvector hA, Matrix.mul_sum]
  exact sum_congr rfl fun i _ => mul_vecMulVec _ _ _

theorem spectral : A = ∑ i, hA.eigenvalues i • vecMulVec (eigenvector hA i) (eigenvector hA i) := by
  conv_lhs => rw [eq_sum_eigenvector hA A]
  exact sum_congr rfl fun i _ => by rw [mulVec_eigenvector, smul_vecMulVec]

end Spectrum

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
