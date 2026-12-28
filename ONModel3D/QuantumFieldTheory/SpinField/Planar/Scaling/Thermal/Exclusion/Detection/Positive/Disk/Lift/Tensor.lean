module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! A unit vector of the square realizes the exterior Gram kernel
inside the physical space. Finite sums then have the norm of their
algebraic tensors, so acting on the square costs exactly the usual
operator norm bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Extension

open scoped RealInnerProductSpace TensorProduct
open Finsupp (linearCombination)

variable {F G H : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : F → G →L[ℝ] H} {k : F → F → ℝ}

private theorem tensor_norm (hgram : ∀ f g x y, ⟪W f x,W g y⟫ = ⟪x,y⟫ * k f g)
    {u : G} (hu : ‖u‖ = 1) (p : F × G →₀ ℝ) (v : F × G → G) :
    ‖linearCombination ℝ (fun i => W i.1 (v i)) p‖ =
      ‖linearCombination ℝ (fun i => v i ⊗ₜ[ℝ] W i.1 u) p‖ := by
  have h (f g : F) : ⟪W f u,W g u⟫ = k f g := by
    rw [hgram,real_inner_self_eq_norm_sq,hu,one_pow,one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,TensorProduct.inner_tmul,h,hgram]

theorem norm_on_products (hgram : ∀ f g x y, ⟪W f x,W g y⟫ = ⟪x,y⟫ * k f g)
    (A : G →L[ℝ] G) (p : F × G →₀ ℝ) :
    ‖linearCombination ℝ (fun i => W i.1 (A i.2)) p‖ ≤
      ‖A‖ * ‖linearCombination ℝ (fun i => W i.1 i.2) p‖ := by
  rcases subsingleton_or_nontrivial G with h|h
  · have hz (x : G) : A x = 0 := h.elim ..
    simp only [hz,map_zero,Finsupp.linearCombination_apply,Finsupp.sum,smul_zero,Finset.sum_const_zero,
      norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨u,hu⟩ := exists_norm_eq G zero_le_one
  rw [tensor_norm hgram hu p (fun i => A i.2),tensor_norm hgram hu p Prod.snd]
  let X := linearCombination ℝ (fun i : F × G => i.2 ⊗ₜ[ℝ] W i.1 u) p
  have he := (A.rTensor H).le_of_opNorm_le (ContinuousLinearMap.norm_rTensor_le H A) X
  simpa only [X,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
    ContinuousLinearMap.rTensor_tmul] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Extension
