module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Defect

/-! Perturb a contraction along the defect of isometry. The operator
norm cost is quadratic in the perturbation, independent of the chosen
contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : StarSubalgebra ℝ (E →L[ℝ] E)} {U V : E →L[ℝ] E} {t : ℝ}
    {x y z Ω : E}

private theorem scalar {a b c : ℝ} (h : a^2+b^2 ≤ c^2) (hc : 0 ≤ c) (d : ℝ) :
    a + d*b ≤ (1+d^2)*c := by
  apply le_of_sq_le_sq _ (by positivity)
  have h₁ : (a + d*b)^2 ≤ (1+d^2)*(a^2+b^2) := by
    linarith only [sq_nonneg (d*a-b)]
  rw [mul_pow]
  exact h₁.trans (mul_le_mul
    (le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (by decide : (2:ℕ) ≠ 0)) h (by positivity) (sq_nonneg _))

def perturb (U V : E →L[ℝ] E) (t : ℝ) := U + t • (V * defect U)

def cost (V : E →L[ℝ] E) (t : ℝ) := 1 + (t*‖V‖)^2

omit [CompleteSpace E] in
theorem cost_pos (V : E →L[ℝ] E) (t : ℝ) : 0 < cost V t := by unfold cost; positivity

theorem perturb_mem (hU : U ∈ A) (hV : V ∈ A) (t : ℝ) : perturb U V t ∈ A :=
  add_mem hU (A.smul_mem (mul_mem hV (defect_mem hU)) t)

theorem perturb_le (hu : ‖U‖ ≤ 1) (V : E →L[ℝ] E) (ht : 0 ≤ t) :
    ‖perturb U V t‖ ≤ cost V t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (cost_pos _ _).le fun w => ?_
  change ‖U w + t • V (defect U w)‖ ≤ _
  refine (norm_add_le ..).trans (le_trans ?_ (scalar (defect_sq hu w)
    (norm_nonneg _) (t*‖V‖)))
  rw [norm_smul,Real.norm_of_nonneg ht,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (V.le_opNorm _) ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
