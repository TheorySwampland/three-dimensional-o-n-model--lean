module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Clip

/-! The positive tail above a multiple of a comparison wave
controls its overlap with the actual vector. No lower bound on the
comparison wave is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

variable {A : Type} [MeasurableSpace A] {μ : Measure A}
  {u w : Lp ℝ 2 μ}

theorem inner_nonneg (hu : 0 ≤ᵐ[μ] ⇑u) (hw : 0 ≤ᵐ[μ] ⇑w) : 0 ≤ ⟪u,w⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu,hw] with x ha hb
  rw [Real.inner_apply]
  exact mul_nonneg ha hb

theorem inner_part (v : Lp ℝ 2 μ) (hw : 0 ≤ᵐ[μ] ⇑w) :
    ⟪v,w⟫_ℝ ≤ ‖Lp.posPart v‖ * ‖w‖ := by
  have hp : 0 ≤ᵐ[μ] ⇑(Lp.posPart v - v) := by
    filter_upwards [Lp.coeFn_sub (Lp.posPart v) v,Lp.coeFn_posPart v] with a ha hb
    rw [ha,Pi.sub_apply,hb,Pi.zero_apply,sub_nonneg]
    exact le_max_left ..
  have he := inner_nonneg hp hw
  rw [inner_sub_left,sub_nonneg] at he
  exact he.trans ((le_abs_self _).trans (abs_real_inner_le_norm ..))

theorem overlap_lower (K : ℝ) (u : Lp ℝ 2 μ) (hw : 0 ≤ᵐ[μ] ⇑w) :
    ‖w‖ ≤ K * ⟪u,w⟫_ℝ + ‖Lp.posPart (w - (K * ‖w‖) • u)‖ := by
  by_cases h : w = 0
  · rw [h,inner_zero_right,mul_zero,zero_add,norm_zero]
    exact norm_nonneg _
  have he := inner_part (w - (K * ‖w‖) • u) hw
  rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_smul_left] at he
  exact le_of_mul_le_mul_right (by linarith only [he]) (norm_pos_iff.mpr h)

theorem clip_le (hw : 0 ≤ᵐ[μ] ⇑w) (hu : 0 ≤ᵐ[μ] ⇑u) {a : ℝ} (ha : 0 ≤ a) :
    ‖Lp.posPart (w - a • u)‖ ≤ ‖w‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [hu,hw,Lp.coeFn_sub w (a • u),Lp.coeFn_smul a u,
    Lp.coeFn_posPart (w - a • u)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₅,h₃,Pi.sub_apply,h₄,Pi.smul_apply,smul_eq_mul,Real.norm_of_nonneg (le_max_right ..)]
  exact (max_le (sub_le_self _ (mul_nonneg ha h₁)) h₂).trans (le_abs_self _)

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
