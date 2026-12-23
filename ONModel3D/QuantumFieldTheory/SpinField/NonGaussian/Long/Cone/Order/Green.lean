module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Field
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Compare

/-! The magnetic profile is an admissible kernel once its value at the origin is removed. It decreases with the distance, and its Yukawa form gives the growth at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter QFTInfra.Foundation
open Harmonic
open Harmonic.Spectrum (Yukawa)
open Height.Wave (Space)
open State (lift green)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {v : ℕ → ℕ} {g : Point 2 → ℝ}
  {μ : Measure ℝ} {x y : Space}

/-- The kernel of the potential, with the value zero at the origin. -/
def clean (g : Point 2 → ℝ) : Space → ℝ := ({0}ᶜ : Set Space).indicator (lift g)

theorem clean_eq (hx : x ≠ 0) : clean g x = g x.ofLp := Set.indicator_of_mem hx _

theorem clean_zero : clean g 0 = 0 := Set.indicator_of_notMem (by simp) _

theorem length_ofLp (x : Space) : Magnetic.length x.ofLp = ‖x‖ := rfl

theorem yukawa_anti (h : Yukawa g μ) (hx : x ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) : g y.ofLp ≤ g x.ofLp := by
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy₀ : 0 < ‖y‖ := hx₀.trans_le hxy
  have hy : y ≠ 0 := norm_pos_iff.mp hy₀
  rw [h.value (State.ofLp_ne hx),h.value (State.ofLp_ne hy),length_ofLp,length_ofLp]
  refine integral_mono_ae ((h.integrable _ hy₀).div_const _) ((h.integrable _ hx₀).div_const _)
    (h.nonneg.mono fun m hm => ?_)
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hxy hm))) hx₀ hxy

theorem yukawa_blow (h : Yukawa g μ) (hx : x ≠ 0) (hx₁ : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) :
    g y.ofLp / ‖x‖ ≤ g x.ofLp := by
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy₀ : y ≠ 0 := norm_pos_iff.mp (by rw [hy]; exact one_pos)
  rw [h.value (State.ofLp_ne hx),h.value (State.ofLp_ne hy₀),length_ofLp,length_ofLp,hy,
    ← integral_div]
  refine integral_mono_ae (((h.integrable _ one_pos).div_const _).div_const _)
    ((h.integrable _ hx₀).div_const _) (h.nonneg.mono fun m hm => ?_)
  simp only [div_one]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hx₁ hm))) hx₀.le

theorem exists_norm {r : ℝ} (hr : 0 < r) : ∃ x : Space, ‖x‖ = r ∧ x ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_norm_eq Space hr.le
  exact ⟨x,hx,norm_pos_iff.mp (hx ▸ hr)⟩

/-- The magnetic profile is an admissible kernel. -/
theorem regular (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) :
    Regular (clean (green ν v)) := by
  obtain ⟨μ,hμ⟩ := State.green_yukawa h hη hη'
  have hpos {x : Space} (hx : x ≠ 0) : 0 < green ν v x.ofLp :=
    Pair.profile_pos h .magnetic (State.ofLp_ne hx)
  refine ⟨?_,fun x => ?_,fun x => ?_,fun R => ?_,fun r R hr => ?_,fun R => ?_,fun K => ?_⟩
  · exact ((Volume.measurable h .magnetic).comp (WithLp.measurable_ofLp ..)).indicator
      (measurableSet_singleton 0).compl
  · by_cases hx : x = 0
    · rw [hx,clean_zero]
    · rw [clean_eq hx]
      exact (hpos hx).le
  · by_cases hx : x = 0
    · rw [hx,neg_zero]
    · rw [clean_eq hx,clean_eq (neg_ne_zero.mpr hx)]
      exact hμ.radial.eq (by rw [length_ofLp,length_ofLp,norm_neg])
  · refine ((State.green_integrable h hη.le (R+1)).mono_set
      (Metric.closedBall_subset_ball (by linarith only))).congr ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [State.off_zero] with x hx
    exact (clean_eq hx).symm
  · obtain ⟨z,hz,hz₀⟩ := exists_norm hr
    refine ⟨green ν v z.ofLp,hpos hz₀,fun x hx _ => ?_⟩
    have hx₀ : x ≠ 0 := norm_pos_iff.mp (hr.trans_le hx)
    rw [clean_eq hx₀]
    exact yukawa_anti hμ hz₀ (hz.trans_le hx)
  · obtain ⟨z,hz,hz₀⟩ := exists_norm (r := max R 1) (lt_max_of_lt_right one_pos)
    refine ⟨green ν v z.ofLp,hpos hz₀,fun x hx hxR => ?_⟩
    rw [clean_eq hx]
    exact yukawa_anti hμ hx (hxR.trans ((le_max_left R 1).trans hz.ge))
  · obtain ⟨z,hz,hz₀⟩ := exists_norm one_pos
    have hp := hpos hz₀
    refine ⟨min 1 (green ν v z.ofLp/(|K|+1)),by positivity,fun x hx hxδ => ?_⟩
    have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [clean_eq hx]
    refine le_trans ?_ (yukawa_blow hμ hx (hxδ.trans (min_le_left _ _)) hz)
    rw [le_div_iff₀ hx₀]
    have h₁ := mul_le_mul_of_nonneg_left (hxδ.trans (min_le_right _ _)) (by positivity : 0 ≤ |K|+1)
    rw [mul_div_cancel₀ _ (by positivity)] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self K) hx₀.le
    linarith only [h₁,h₂,hx₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
