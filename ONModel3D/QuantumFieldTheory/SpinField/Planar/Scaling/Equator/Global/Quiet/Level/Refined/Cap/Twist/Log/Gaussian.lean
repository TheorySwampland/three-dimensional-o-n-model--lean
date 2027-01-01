module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Gaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A Gaussian translation preserves the half-exponential horizontal
bound on each finite strip. Its constant may depend on the smoothing
width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open MeasureTheory Filter Real
open scoped Topology

variable {a : ℝ → ℂ} {B : ℝ} {n : ℕ}

theorem strip (hB : ∀ t, ‖a t‖ ≤ B * exp (|t|/2)) (hp : 0 ≤ B)
    (hn : 0 < n) (h : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ h → ‖test a n z‖ ≤ C * exp (|z.re|/2) := by
  let D := B * exp (((n:ℝ)*h)^2 + 1)
  refine ⟨∫ u : ℝ, exp (-(1/2) * u^2) * D,fun z hz => ?_⟩
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (((integrable_exp_neg_mul_sq
    (half_pos one_pos)).mul_const D).mul_const _)
  filter_upwards with u
  rw [norm_mul,size]
  refine (mul_le_mul_of_nonneg_left (hB _) (by positivity)).trans ?_
  have hi : ((n:ℝ)*z.im)^2 ≤ ((n:ℝ)*h)^2 := by
    apply sq_le_sq.mpr
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hz.trans (le_abs_self h)) (abs_nonneg _)
  have hu : |u/n| ≤ |u| := by
    rw [abs_div,show |(n:ℝ)| = n by simp]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hn)
  have hl : -(1:ℝ)*u^2 + ((n:ℝ)*z.im)^2 + |z.re + u/n|/2 ≤
      -(1/2)*u^2 + (((n:ℝ)*h)^2 + 1) + |z.re|/2 := by
    nlinarith only [hi,hu,abs_add_le z.re (u/n),sq_abs u,sq_nonneg (|u| - 1)]
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) hp
  simp only [Real.exp_add] at he
  unfold D
  simpa only [Real.exp_add,mul_assoc,mul_left_comm,mul_comm,neg_mul] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
