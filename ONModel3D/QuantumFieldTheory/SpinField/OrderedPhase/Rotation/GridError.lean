module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.WeakGrid
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Average
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Displacement

/-! The product of the signed grid kernel and the error in the translated
test average tends to zero in L¹. The inverse distance is locally
integrable in dimension three, so the origin needs no removal term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Rotation

open Critical (RealTest)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {K : Site → ℝ} {B : ℝ} {R : ℕ → Scale}

theorem tendsto_grid_error (hB : 0 ≤ B) (hK : ∀ x, |K x| ≤ B / (1 + dist x 0))
    (hR : Tendsto R atTop atTop) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    Tendsto (fun n => (∫ z, gridKernel K (R n) z * gridAverage (R n) f g z) -
      (∫ z, gridKernel K (R n) z * averaged f g z)) atTop (𝓝 0) := by
  obtain ⟨L,M,_,_,hu⟩ := exists_gridAverage_bound f g hf hg
  let J (z : Point 2) := B / ‖z‖
  have hJ : ∀ᵐ z ∂volume, ‖J z‖ ≤ B / ‖z‖ :=
    Eventually.of_forall fun z => (Real.norm_of_nonneg (div_nonneg hB (norm_nonneg z))).le
  have hJm : AEStronglyMeasurable J volume :=
    aestronglyMeasurable_const.div₀ continuous_norm.aestronglyMeasurable
  let S := Metric.closedBall (0 : Point 2) L
  have hj : Integrable (S.indicator J) := (integrable_indicator_iff
    Metric.isClosed_closedBall.measurableSet).mpr
      ((locallyIntegrable_displacement hJm hJ).integrableOn_isCompact (isCompact_closedBall _ _))
  have hi := (hj.mul_const M).add (integrable_displacement hJm hJ f g hf hg).norm
  have hi₁ (n : ℕ) := integrable_grid_pair K (R n) f g hf hg
  have hi₂ (n : ℕ) := integrable_displacement (measurable_gridKernel K (R n)).aestronglyMeasurable
    (grid_bound hK (R n)) f g hf hg
  have hd : Tendsto (fun n => ∫ z, gridKernel K (R n) z * gridAverage (R n) f g z -
      gridKernel K (R n) z * averaged f g z) atTop (𝓝 (∫ _ : Point 2, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun n => ((hi₁ n).sub (hi₂ n)).aestronglyMeasurable) ?_ hi ?_
    · filter_upwards [eventually_fine hR] with n hn
      filter_upwards [grid_bound hK (R n)] with z hz
      have hp : 0 ≤ J z := div_nonneg hB (norm_nonneg _)
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · change _ ≤ S.indicator J z * M
        by_cases hs : z ∈ S
        · rw [norm_mul,Set.indicator_of_mem hs]
          exact mul_le_mul hz (hu _ hn z).1 (norm_nonneg _) hp
        · have ht : L < ‖z‖ := by simpa [S,Metric.mem_closedBall] using hs
          rw [(hu _ hn z).2 ht,mul_zero,norm_zero,Set.indicator_of_notMem hs,zero_mul]
      · change _ ≤ ‖J z * averaged f g z‖
        rw [norm_mul,norm_mul,Real.norm_of_nonneg hp]
        exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    · filter_upwards [ae_all_iff.mpr fun n => grid_bound hK (R n)] with z hz
      simp only [← mul_sub]
      apply isBoundedUnder_le_mul_tendsto_zero
      · exact isBoundedUnder_of_eventually_le (a := B / ‖z‖) (Eventually.of_forall hz)
      · simpa only [sub_self] using
          (tendsto_gridAverage hR f g hf hg z).sub_const (averaged f g z)
  simpa only [integral_sub (hi₁ _) (hi₂ _),integral_zero] using hd

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
