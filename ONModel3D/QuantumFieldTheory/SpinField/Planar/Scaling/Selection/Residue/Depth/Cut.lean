module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Table

/-! On the graph supremum space a fixed positive margin in the table
weight gives operator-norm convergence of the complexity cutoffs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter Real Meet.Weight BoundedContinuousFunction
open scoped Topology

variable {Ω : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω] (R : Type*)
    [NormedAddCommGroup R] [NormedSpace ℝ R] {Λ : Ω → ℝ} {δ : ℝ}

theorem relax_limit (hΛ : ∀ x, 0 ≤ Λ x) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => relax R Λ hΛ δ hδ.le -
      ((table R Λ hΛ).mask n).comp (relax R Λ hΛ δ hδ.le)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => exp (-δ * n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  apply ContinuousLinearMap.opNorm_le_bound _ (exp_pos _).le
  intro v
  rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, norm_sub_rev, mul_comm]
  apply Space.exterior hδ.le (norm_nonneg _)
  intro x
  change ‖exp (-δ * Λ x) • v x‖ ≤ ‖v‖ * exp (-δ * Λ x)
  rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm x) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
