module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Space
import Mathlib.Analysis.CStarAlgebra.Spectrum
import UniqueCFT.Entropy.MatrixTraceRestriction

/-! Tensoring with unused legs and extending a real reading to complex
vectors preserve the uniform operator bound at every lattice size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {A I J K : Type*} [Fintype A] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq A] [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem norm_right (x : Matrix A A ℂ) : ‖x ⊗ₖ (1 : Matrix K K ℂ)‖ ≤ ‖x‖ := by
  let f : Matrix A A ℂ →⋆ₙₐ[ℂ] Matrix (A × K) (A × K) ℂ :=
    { toFun := fun z => z ⊗ₖ (1 : Matrix K K ℂ)
      map_zero' := zero_kronecker _
      map_add' := fun _ _ => add_kronecker _ _ _
      map_smul' := fun _ _ => smul_kronecker _ _ _
      map_mul' := fun _ _ => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_star' := fun _ => by rw [star_tensor, star_one] }
  exact NonUnitalStarAlgHom.norm_apply_le f x

theorem norm_left (x : Matrix A A ℂ) : ‖(1 : Matrix K K ℂ) ⊗ₖ x‖ ≤ ‖x‖ := by
  let f : Matrix A A ℂ →⋆ₙₐ[ℂ] Matrix (K × A) (K × A) ℂ :=
    { toFun := fun z => (1 : Matrix K K ℂ) ⊗ₖ z
      map_zero' := kronecker_zero _
      map_add' := fun _ _ => kronecker_add _ _ _
      map_smul' := fun _ _ => kronecker_smul _ _ _
      map_mul' := fun _ _ => by rw [← mul_kronecker_mul, Matrix.one_mul]
      map_star' := fun _ => by rw [star_tensor, star_one] }
  exact NonUnitalStarAlgHom.norm_apply_le f x

theorem norm_west_le (x : Matrix I I ℂ) : ‖west J K x‖ ≤ ‖x‖ :=
  (norm_right (K := K) (x ⊗ₖ (1 : Matrix J J ℂ))).trans (norm_right x)

theorem norm_east_le (y : Matrix J J ℂ) : ‖east I K y‖ ≤ ‖y‖ :=
  (norm_right (K := K) ((1 : Matrix I I ℂ) ⊗ₖ y)).trans (norm_left y)

theorem norm_complex_le (x : Matrix A A ℝ) : ‖x.map Complex.ofReal‖ ≤ ‖x‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  have h := add_le_add
    (UniqueCFT.Entropy.Mutual.sq_mulVec_le x fun i => (v i).re)
    (UniqueCFT.Entropy.Mutual.sq_mulVec_le x fun i => (v i).im)
  simp only [ofLp_toEuclideanCLM, Complex.sq_norm, Complex.normSq_apply, Matrix.mulVec,
    dotProduct, Matrix.map_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    Finset.sum_add_distrib, mul_add] at h ⊢
  simp only [sq] at h ⊢
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave
end
