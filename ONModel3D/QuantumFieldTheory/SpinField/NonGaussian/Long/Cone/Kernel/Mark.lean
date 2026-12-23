module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Extend

/-! The first mark has total mass at most one. Averaging the end point over a large ball replaces the free kernel by its ball mass, and the ratio of the masses of two balls with a fixed difference of the radii tends to one by quadratic growth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

variable {U : Space → ℝ≥0∞} {w : Space → ℝ≥0∞} {A : Space → Space → ℝ≥0∞} {x y z : Space}
  {M : ℝ≥0∞} {t : ℝ}

private theorem mark_ratio (h : Green U) (hA : Killed U w A) (hw : Small w M t) (x : Space)
    {s R : ℝ} (hs : ‖x‖+t ≤ s) :
    (∫⁻ z, A x z * w z) * mass U (R-s) ≤ mass U R := by
  have hu := h.free_measurable
  have hm : Measurable fun z => A x z * w z := (left_section hA.measurable x).mul hw.measurable
  have hswap : (∫⁻ y in ball x R, comp w A (free U) x y) =
      ∫⁻ z, A x z * w z * ∫⁻ y in ball x R, U (z-y) := by
    unfold comp
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun z => ?_
      exact lintegral_const_mul _ (h.continuous.measurable.comp (measurable_const.sub measurable_id))
    · exact ((hm.comp measurable_snd).mul
        (hu.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
  rw [← lintegral_mul_const _ hm]
  calc (∫⁻ z, A x z * w z * mass U (R-s)) ≤ ∫⁻ z, A x z * w z * ∫⁻ y in ball x R, U (z-y) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ ball (0:Space) t
        · refine mul_le_mul_right ?_ _
          rw [← h.mass_center z]
          simp_rw [h.swap z]
          refine lintegral_mono_set (ball_subset_ball' ?_)
          have h₁ : dist z x ≤ ‖z‖+‖x‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
          have h₂ := mem_ball_zero_iff.mp hz
          linarith
        · simp [hw.zero z hz]
    _ = ∫⁻ y in ball x R, comp w A (free U) x y := hswap.symm
    _ ≤ ∫⁻ y in ball x R, U (y-x) := by
        refine lintegral_mono fun y => ?_
        rw [h.swap y x]
        exact le_add_self.trans_eq (hA.right x y)
    _ = mass U R := h.mass_center x R

/-- The first mark has mass at most one. -/
theorem Killed.mark_le_one (h : Green U) (hA : Killed U w A) (hw : Small w M t) (x : Space) :
    (∫⁻ z, A x z * w z) ≤ 1 := by
  let s := |‖x‖+t|+1
  have hs : 0 < s := by positivity
  have hst : ‖x‖+t ≤ s := (le_abs_self _).trans (by simp [s])
  have hb (R : ℝ) (hR : s < R) : (∫⁻ z, A x z * w z) ≤ ENNReal.ofReal ((R/(R-s))^2) := by
    have hp : 0 < R-s := sub_pos.mpr hR
    have hk := h.mass_dilate ((one_le_div hp).mpr (by linarith : R-s ≤ R)) (R-s)
    rw [div_mul_cancel₀ _ hp.ne'] at hk
    exact (ENNReal.mul_le_mul_iff_left (h.mass_pos hp).ne' (h.mass_finite _)).mp
      ((mark_ratio h hA hw x hst).trans hk)
  have ht : Tendsto (fun R : ℝ => ENNReal.ofReal ((R/(R-s))^2)) atTop (𝓝 1) := by
    have hr : Tendsto (fun R : ℝ => R/(R-s)) atTop (𝓝 1) := by
      have h₀ : Tendsto (fun R : ℝ => 1 + s/(R-s)) atTop (𝓝 (1+0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id))
      rw [add_zero] at h₀
      refine h₀.congr' ?_
      filter_upwards [eventually_gt_atTop s] with R hR
      have := (sub_pos.mpr hR).ne'
      field_simp
      ring
    have hk := (ENNReal.continuous_ofReal.tendsto _).comp (hr.pow 2)
    rwa [one_pow,ENNReal.ofReal_one] at hk
  exact ge_of_tendsto ht ((eventually_gt_atTop s).mono hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
