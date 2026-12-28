module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first sine moment on the semicircle picks out precisely the
linear part of a polynomial. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Set
open scoped Real

private theorem cos_integral (n : ℕ) (hn : 0 < n) :
    (∫ t in (0 : ℝ)..π, Real.cos (n * t)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left _ (by positivity : (n : ℝ) ≠ 0),
    integral_cos, Real.sin_nat_mul_pi, mul_zero, Real.sin_zero, sub_zero, smul_zero]

theorem sine_project (n : ℕ) :
    (∫ t in (0 : ℝ)..π, Real.sin (n * t) * (Real.sin t / 2)) =
      if n = 1 then π / 4 else 0 := by
  rcases n with _ | _ | n
  · simp
  · have he : ∀ t : ℝ, Real.sin ((1 : ℕ) * t) * (Real.sin t / 2) = Real.sin t ^ 2 / 2 :=
      fun t => by push_cast; ring
    simp only [he, ite_true, intervalIntegral.integral_div, integral_sin_sq]
    simp
    ring
  have he (t : ℝ) : Real.sin (↑(n+2) * t) * (Real.sin t / 2) =
      (Real.cos (↑(n+1) * t) - Real.cos (↑(n+3) * t)) / 4 := by
    rw [show (↑(n+1) : ℝ) * t = ↑(n+2) * t - t by push_cast; ring,
      show (↑(n+3) : ℝ) * t = ↑(n+2) * t + t by push_cast; ring,
      Real.cos_sub, Real.cos_add]
    ring
  have hc (m : ℕ) : IntervalIntegrable (fun t => Real.cos (m * t)) volume 0 π :=
    (show Continuous (fun t => Real.cos (m * t)) by fun_prop).intervalIntegrable _ _
  change (∫ t in (0 : ℝ)..π, Real.sin (↑(n+2) * t) * (Real.sin t / 2)) =
    if n + 2 = 1 then π / 4 else 0
  simp only [he, intervalIntegral.integral_div, intervalIntegral.integral_sub (hc _) (hc _),
    cos_integral _ (Nat.succ_pos _), sub_zero, zero_div, ite_eq_right (show n + 2 ≠ 1 by omega)]

theorem angle_substitution {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ r in Ioo (0 : ℝ) 1, g r) =
    ∫ t in (0 : ℝ)..π, g ((1 - Real.cos t) / 2) * (Real.sin t / 2) := by
  let f := fun t => (1 - Real.cos t) / 2
  have hd (t : ℝ) : HasDerivAt f (Real.sin t / 2) t := by
    simpa only [neg_neg] using ((Real.hasDerivAt_cos t).const_sub 1).div_const 2
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (f' := fun t => Real.sin t / 2) (fun t _ => hd t) (by fun_prop) hg
  rw [show f 0 = 0 by simp [f], show f π = 1 by norm_num [f],
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  exact h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
