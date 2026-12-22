module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Graph

/-! Dependence on the remaining squared radii, up to and including their
zero faces. This permits integration of an entire holding time at a site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} (g : Graph I E)

theorem Graph.continuous_weaken (e : E) : Continuous fun q => g.weaken q e :=
  (continuous_const.mul (continuous_apply (g.left e)).sqrt).mul
    (continuous_apply (g.right e)).sqrt

variable [Fintype I] [Fintype E]

theorem continuous_coefficient (p : Charge I) :
    Continuous fun q => coefficient g.charge (g.weaken q) p := by
  simp only [← Current.insertion_generating,Current.generating]
  refine (Current.insertion p).continuous.comp (NormedSpace.exp_continuous.comp ?_)
  exact continuous_finsetSum _ fun d _ =>
    ((g.continuous_weaken d.1).div_const 2).smul continuous_const

theorem continuous_vacuum : Continuous (vacuum g) := by
  unfold vacuum
  simpa only [coefficient_one] using continuous_coefficient g 1

theorem continuous_source (a b : I) : Continuous fun q => source g q a b :=
  ((continuous_apply a).sqrt.mul (continuous_apply b).sqrt).mul
    (continuous_coefficient g (evaluation a / evaluation b))

theorem continuous_response (a b : I) : Continuous fun q => response g q a b := by
  simp only [response_eq]
  exact (continuous_source g a b).div (continuous_vacuum g) fun q => (vacuum_pos g q).ne'

theorem vacuum_mono {q r : I → ℝ} (h : q ≤ r) : vacuum g q ≤ vacuum g r := by
  refine hasSum_le (fun m => ?_) (Current.hasSum_partition g.charge (g.weaken q))
    (Current.hasSum_partition g.charge (g.weaken r))
  unfold Current.sector
  split
  · unfold Current.weight
    refine Finset.prod_le_prod₀ (fun d _ => div_nonneg
      (pow_nonneg (Current.rate_nonneg (g.weaken_nonneg q) d) _) (by positivity)) ?_
    intro d _
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Current.rate_nonneg (g.weaken_nonneg q) d)
        (div_le_div_of_nonneg_right (g.weaken_mono h d.1) zero_le_two) _) (by positivity)
  · exact le_rfl

theorem source_mono {q r : I → ℝ} (h : q ≤ r) (a b : I) :
    source g q a b ≤ source g r a b := by
  rw [source_eq,source_eq]
  exact mul_le_mul (vacuum_mono g h) (response_mono g h a b) (response_nonneg _ _ _ _)
    (vacuum_pos _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
