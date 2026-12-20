module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Circle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Gaussian bounds around zero and the two identified endpoints of the
momentum interval, ising-ii/random.md, lines 143–148. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open MeasureTheory Real

theorem integral_gaussian_le {c : ℝ} (hc : 0 < c) :
    (∫ x : Angle, exp (-c * x.val^2) ∂circle) ≤ √(π / c) / (2 * π) := by
  have hf : Continuous (fun x : ℝ => exp (-c * x^2)) := by fun_prop
  rw [integral_circle hf, intervalIntegral.integral_of_le angle_order, ← integral_gaussian c]
  exact div_le_div_of_nonneg_right (setIntegral_le_integral (integrable_exp_neg_mul_sq hc)
    (ae_of_all _ fun _ => (exp_pos _).le)) (by positivity)

private theorem integral_fold_even {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ x, f (-x) = f x) :
    (∫ x : Angle, f (π - |x.val|) ∂circle) = ∫ x : Angle, f x.val ∂circle := by
  have hg : Continuous (fun x : ℝ => f (π - |x|)) := hf.comp (continuous_const.sub continuous_abs)
  have hl : (∫ x in -π..0, f (π - |x|)) = ∫ x in 0..π, f x := by
    calc
      _ = ∫ x in -π..0, f (π + x) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (neg_nonpos.mpr pi_pos.le)] at hx
        rw [abs_of_nonpos hx.2, sub_neg_eq_add]
      _ = _ := by rw [intervalIntegral.integral_comp_add_left, add_neg_cancel, add_zero]
  have hr : (∫ x in 0..π, f (π - |x|)) = ∫ x in -π..0, f x := by
    calc
      _ = ∫ x in 0..π, f (x - π) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le pi_pos.le] at hx
        rw [abs_of_nonneg hx.1, ← neg_sub x π, he]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_right, zero_sub, sub_self]
  rw [integral_circle hg, integral_circle hf,
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-π) 0)
      (hg.intervalIntegrable 0 π), hl, hr, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-π) 0)
      (hf.intervalIntegrable 0 π)]

theorem integral_gaussian_fold {c : ℝ} (hc : 0 < c) :
    (∫ x : Angle, exp (-c * (π - |x.val|)^2) ∂circle) ≤ √(π / c) / (2 * π) := by
  have hf : Continuous (fun x : ℝ => exp (-c * x^2)) := by fun_prop
  exact (integral_fold_even hf fun x => by simp).trans_le (integral_gaussian_le hc)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
