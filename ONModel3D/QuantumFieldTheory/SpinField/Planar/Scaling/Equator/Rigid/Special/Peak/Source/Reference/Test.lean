module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Smooth
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! Smooth signed windows in the logarithmic shift of the
axial pair. Differentiating a window preserves its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Equator.Quiet.Profile (bump bump_smooth bump_compact bump_support smooth width width_mono)
open scoped Topology ContDiff

structure Test (j : ℝ → ℝ) : Prop where
  regular : ContDiff ℝ ∞ j
  compact : HasCompactSupport j
  support : ∀ v, 1 < |v| → j v = 0

variable {j : ℝ → ℝ}

theorem test_bump : Test bump := ⟨bump_smooth, bump_compact, fun _ => bump_support⟩

theorem Test.derivative (h : Test j) : Test (deriv j) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.regular).2, h.compact.deriv, ?_⟩
  intro v hv
  have he : j =ᶠ[𝓝 v] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hv] with w hw using
      h.support w hw
  rw [he.deriv_eq, deriv_const]

theorem Test.integrable (h : Test j) : Integrable j :=
  h.regular.continuous.integrable_of_hasCompactSupport h.compact

theorem Test.zero (h : Test j) : (∫ v, deriv j v) = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable
    (fun v => (h.regular.differentiable (by simp) v).hasDerivAt)
    h.derivative.integrable h.integrable

theorem Test.bounds (h : Test j) : ∃ H > (0:ℝ), (∀ x, |j x| ≤ H) ∧
    ∀ x y, |j x-j y| ≤ H * |x-y| := by
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuous h.regular.continuous
  obtain ⟨K,hK⟩ := (h.compact.fderiv ℝ).exists_bound_of_continuous
    (h.regular.continuous_fderiv (by simp))
  refine ⟨max 1 (max C K),zero_lt_one.trans_le (le_max_left ..),fun x => ?_,fun x y => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hC x).trans (le_max_of_le_right (le_max_left ..))
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => h.regular.differentiable (by simp) p)
    (fun p _ => (hK p).trans (le_max_of_le_right (le_max_right ..)))
    (mem_univ y) (mem_univ x)

theorem Test.sample (h : Test j) (t : ℝ) (f : ℕ → ℝ) :
    Integrable (fun v => j v * f (width (t-v))) := by
  obtain ⟨C,hC⟩ := ((Set.finite_Iic (width (t+1))).image (fun w => |f w|)).bddAbove
  have hm : Measurable (fun v => f (width (t-v))) :=
    (measurable_from_nat (f := f)).comp
      (Nat.measurable_ceil.comp (measurable_exp.comp (measurable_const.sub measurable_id)))
  refine (h.integrable.abs.mul_const C).mono'
    (h.regular.continuous.measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards with v
  rcases le_or_gt |v| 1 with hv|hv
  · have hu : width (t-v) ≤ width (t+1) := width_mono (by linarith only [(abs_le.mp hv).1])
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hC ⟨_,hu,rfl⟩) (abs_nonneg _)
  simp [h.support _ hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
