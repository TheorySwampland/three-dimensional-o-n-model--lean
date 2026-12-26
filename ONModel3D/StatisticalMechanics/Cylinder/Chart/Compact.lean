module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Exterior
import Mathlib.Tactic

/-! The rescaled Jacobian converges to one uniformly on every fixed compact ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open Direction FixedCenter.Large.Radial

variable {C t ε : ℝ}

theorem measurable_projected (N : ℕ+) : Measurable (projected (N := N)) := by
  refine Measurable.of_eval fun i => ?_
  simp only [projected_apply]
  exact (smooth_frame (order N) i).continuous.measurable.div
    (smooth_frame (order N) 0).continuous.measurable

theorem measurable_weight (N : ℕ+) : Measurable (weight (N := N)) :=
  (continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp
    (measurable_fderiv ℝ (projected (N := N))))).mul
      (((continuous_height N).measurable.comp (measurable_projected N)).pow_const _)

theorem eventually_region (N : ℕ+) (R : ℝ) (ht : 0 < t) :
    ∀ᶠ L : ℕ+ in atTop, Metric.closedBall 0 R ⊆ region N L t := by
  filter_upwards [(sqrt_limit.const_mul_atTop ht).eventually (eventually_gt_atTop R)] with L hL
  exact Metric.closedBall_subset_ball hL

theorem uniform_weight (N : ℕ+) (R : ℝ) (he : 0 < ε) :
    ∀ᶠ L : ℕ+ in atTop, ∀ a : Field N, a ∈ Metric.closedBall 0 R →
      |weight (scale L a) - 1| < ε := by
  obtain ⟨δ, hd, hw⟩ := Metric.continuousAt_iff.mp (continuousAt_weight N) ε he
  filter_upwards [eventually_region N R hd] with L hL
  intro a ha
  simpa [Real.dist_eq, weight_zero] using hw (Metric.mem_ball.mp (scale_mem.mpr (hL ha)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Patch.compact (h : Patch N t) (R : ℝ) (hC : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ L : ℕ+ in atTop, ∀ F : Spin N → E, StronglyMeasurable F → (∀ s, ‖F s‖ ≤ C) →
      ‖(area N * Real.sqrt L.val ^ (N.val - 1)) •
        (∫ s in point L '' Metric.closedBall 0 R, F s ∂sphereLaw N) -
          ∫ a in Metric.closedBall 0 R, F (point L a)‖ < ε := by
  let A := Metric.closedBall (0 : Field N) R
  let V := volume.real A
  have hv : 0 ≤ V := measureReal_nonneg
  let δ := ε / (C * V + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have he' : δ * C * V < ε := by
    have hh : δ * (C * V + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [eventually_region N R h.pos, uniform_weight N R hd] with L hL hW
  intro F hm hf
  rw [h.integral measurableSet_closedBall hL F]
  have hi : Integrable (fun a => F (point L a)) (volume.restrict A) :=
    Integrable.mono' (integrableOn_const (C := C) measure_closedBall_lt_top.ne)
      (hm.comp_measurable (continuous_point N L).measurable).aestronglyMeasurable
      (ae_of_all _ fun a => hf _)
  have hw := ((measurable_weight N).comp (continuous_scale N L).measurable).stronglyMeasurable
  have hj : Integrable (fun a => weight (scale L a) • F (point L a)) (volume.restrict A) := by
    refine Integrable.mono' (integrableOn_const (C := 2*C) measure_closedBall_lt_top.ne)
      (hw.smul (hm.comp_measurable (continuous_point N L).measurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with a ha
    rw [norm_smul, Real.norm_of_nonneg (weight_nonneg _)]
    exact mul_le_mul (h.weight_le (hL ha)) (hf _) (norm_nonneg _) (by norm_num)
  rw [← integral_sub hj hi]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
    (C := δ * C) ?_) he'
  intro a ha
  rw [show weight (scale L a) • F (point L a) - F (point L a) =
    (weight (scale L a) - 1) • F (point L a) by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hW a ha).le (hf _) (norm_nonneg _) hd.le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
