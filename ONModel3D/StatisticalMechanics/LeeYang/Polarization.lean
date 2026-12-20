module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Latitude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! Ordinary complex squares of a real-linear form in orthonormal
coordinates, and the odd spherical moments, continuity/cone-source.md,
lines 48–55. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory PhaseDiagram
open Length (pole)
open scoped InnerProductSpace

variable {N : ℕ+}

private theorem expand_form (F : SpinSpace N →ₗ[ℝ] ℂ)
    (b : OrthonormalBasis (Fin N) ℝ (SpinSpace N)) (x : SpinSpace N) :
    (∑ i, (⟪b i, x⟫_ℝ : ℂ) * F (b i)) = F x := by
  simpa only [map_sum, map_smul, Complex.real_smul] using congrArg F (b.sum_repr' x)

private theorem basis_sum_form_sq (F : SpinSpace N →ₗ[ℝ] ℂ)
    (b c : OrthonormalBasis (Fin N) ℝ (SpinSpace N)) :
    (∑ i, F (b i) ^ 2) = ∑ j, F (c j) ^ 2 := by
  calc
    _ = ∑ i, ∑ j, ((⟪c j, b i⟫_ℝ : ℂ) * F (c j)) * F (b i) := by
      simp only [← Finset.sum_mul, expand_form, sq]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [mul_right_comm (↑⟪c j, _⟫_ℝ : ℂ) (F (c j)), real_inner_comm _ (c j)]
      rw [← Finset.sum_mul, expand_form, sq]

theorem sum_form_sq (F : SpinSpace N →ₗ[ℝ] ℂ) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    (∑ k : Fin N, F (U (pole k)) ^ 2) = ∑ k : Fin N, F (pole k) ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  simpa only [b, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, pole] using
    basis_sum_form_sq F (b.map U) b

theorem sphereMoment_odd (F : SpinSpace N →ₗ[ℝ] ℂ) (n : ℕ) :
    (∫ σ : Spin N, F σ.val ^ (2*n+1) ∂sphereLaw N) = 0 := by
  let U := LinearIsometryEquiv.neg ℝ (E := SpinSpace N)
  have ht (σ : Spin N) : (rotateSpin U σ).val = -σ.val := rfl
  have h := (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding
    (fun σ => F σ.val ^ (2*n+1))
  simp only [ht, map_neg, (odd_two_mul_add_one n).neg_pow, integral_neg] at h
  exact neg_eq_self.mp h

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
