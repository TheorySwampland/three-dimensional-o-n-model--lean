module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Grid
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Common-position averages of two compact tests. At mesh at most one,
rounding enlarges the support bounds by at most one, independently of
the scale and of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open Filter MeasureTheory QFTInfra.Foundation
open Critical (RealTest)
open scoped Topology

theorem continuous_averaged (f g : RealTest) (hf : HasCompactSupport (⇑f))
    (hg : HasCompactSupport (⇑g)) : Continuous (averaged f g) := by
  obtain ⟨B,hB⟩ := hg.exists_bound_of_continuous g.continuous
  have hi : Integrable (⇑f) := f.continuous.integrable_of_hasCompactSupport hf
  refine continuous_of_dominated (F := fun z x => f x * g (x + z))
    (fun z => ?_) (fun z => ?_) (hi.norm.mul_const B) ?_
  · exact (f.continuous.mul (g.continuous.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · exact ae_of_all _ fun _ =>
      continuous_const.mul (g.continuous.comp (continuous_const.add continuous_id))

private theorem exists_displacement_bound (f g : RealTest) (hf : HasCompactSupport (⇑f))
    (hg : HasCompactSupport (⇑g)) :
    ∃ L : ℝ, 0 < L ∧ ∀ x z : Point 2, L < ‖z‖ → f x * g (x + z) = 0 := by
  obtain ⟨a,ha,hf'⟩ := hf.exists_pos_le_norm
  obtain ⟨b,hb,hg'⟩ := hg.exists_pos_le_norm
  refine ⟨a+b,add_pos ha hb,fun x z hz => ?_⟩
  by_cases hx : a ≤ ‖x‖
  · rw [hf' x hx,zero_mul]
  · have h := norm_sub_le (x + z) x
    rw [add_sub_cancel_left] at h
    rw [hg' (x+z) (by linarith),mul_zero]

theorem compact_averaged (f g : RealTest) (hf : HasCompactSupport (⇑f))
    (hg : HasCompactSupport (⇑g)) : HasCompactSupport (averaged f g) := by
  obtain ⟨L,_,hL⟩ := exists_displacement_bound f g hf hg
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point 2) L)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  apply le_of_not_gt
  intro h
  exact hz (integral_eq_zero_of_ae (ae_of_all _ fun x => hL x z h))

private theorem norm_le_snap_add_one {r : Scale} (hr : r.val⁻¹ ≤ 1) (x : Point 2) :
    ‖x‖ ≤ ‖snap r x‖ + 1 := by
  have h := (snap_near r x).trans hr
  rw [norm_sub_rev] at h
  linarith only [h,norm_le_norm_sub_add x (snap r x)]

theorem exists_gridAverage_majorant (f g : RealTest) (hf : HasCompactSupport (⇑f))
    (hg : HasCompactSupport (⇑g)) :
    ∃ B : Point 2 → ℝ, Integrable B ∧ ∀ r : Scale, r.val⁻¹ ≤ 1 →
      ∀ z x : Point 2, ‖f (snap r x) * g (snap r x + snap r z)‖ ≤ B x := by
  obtain ⟨L,_,hL⟩ := hf.exists_pos_le_norm
  obtain ⟨a,ha⟩ := hf.exists_bound_of_continuous f.continuous
  obtain ⟨b,hb⟩ := hg.exists_bound_of_continuous g.continuous
  let U := Metric.closedBall (0 : Point 2) (L+1)
  refine ⟨U.indicator (fun _ => a*b),?_,fun r hr z x => ?_⟩
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  · by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx,norm_mul]
      exact mul_le_mul (ha _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha 0))
    · rw [Set.indicator_of_notMem hx]
      have h : L + 1 < ‖x‖ := by simpa [U,Metric.mem_closedBall] using hx
      rw [hL _ (by linarith only [h,norm_le_snap_add_one hr x]),zero_mul,norm_zero]

theorem tendsto_gridAverage {R : ℕ → Scale} (hR : Tendsto R atTop atTop)
    (f g : RealTest) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (z : Point 2) : Tendsto (fun n => gridAverage (R n) f g z) atTop (𝓝 (averaged f g z)) := by
  obtain ⟨B,hB,hbound⟩ := exists_gridAverage_majorant f g hf hg
  unfold gridAverage averaged
  refine tendsto_integral_filter_of_dominated_convergence B
    (.of_forall fun n => ?_) ?_ hB (ae_of_all _ fun x => ?_)
  · exact ((f.continuous.measurable.comp (measurable_snap (R n))).mul
      (g.continuous.measurable.comp ((measurable_snap (R n)).add measurable_const))).aestronglyMeasurable
  · exact (eventually_fine hR).mono fun n hn => ae_of_all _ (hbound (R n) hn z)
  · exact ((f.continuous.tendsto x).comp (tendsto_snap hR x)).mul
      ((g.continuous.tendsto (x+z)).comp ((tendsto_snap hR x).add (tendsto_snap hR z)))

theorem exists_gridAverage_bound (f g : RealTest) (hf : HasCompactSupport (⇑f))
    (hg : HasCompactSupport (⇑g)) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ ∀ r : Scale, r.val⁻¹ ≤ 1 → ∀ z : Point 2,
      ‖gridAverage r f g z‖ ≤ M ∧ (L < ‖z‖ → gridAverage r f g z = 0) := by
  obtain ⟨B,hB,hbound⟩ := exists_gridAverage_majorant f g hf hg
  obtain ⟨L,hL,hsep⟩ := exists_displacement_bound f g hf hg
  refine ⟨L+1,max 1 (∫ x, B x),by positivity,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun r hr z => ⟨?_,fun hz => ?_⟩⟩
  · exact (norm_integral_le_of_norm_le hB (ae_of_all _ (hbound r hr z))).trans (le_max_right _ _)
  · have h : L < ‖snap r z‖ := by linarith only [hz,norm_le_snap_add_one hr z]
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => hsep (snap r x) _ h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
