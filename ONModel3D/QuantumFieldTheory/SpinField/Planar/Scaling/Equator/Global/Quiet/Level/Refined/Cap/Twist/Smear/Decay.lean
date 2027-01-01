module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A Gaussian absorbs any fixed exponential in the interval
length as well as either a real or a natural polynomial exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter Set Real
open scoped Topology

variable {d L B γ : ℝ} {N : ℕ}

theorem negligible (hγ : 0 < γ) (A B m : ℝ) :
    Tendsto (fun L : ℝ => exp (A*L+B) * (1+L)^m * exp (-γ*L^2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℝ => exp (-L)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((A+|B|+|m|+1)/γ)] with L hL h
  have hp := zero_le_one.trans hL
  have hq : A+|B|+|m|+1 ≤ L*γ := (div_le_iff₀ hγ).mp h
  have hb : B ≤ |B| * L := (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg _) hL)
  have hl : log (1+L) ≤ L := by linarith only [log_le_sub_one_of_pos (show 0 < 1+L by positivity)]
  have hm := mul_le_mul_of_nonneg_right hl (abs_nonneg m)
  have hm' := mul_le_mul_of_nonneg_left (le_abs_self m)
    (log_nonneg (by linarith only [hp] : 1 ≤ 1+L))
  rw [rpow_def_of_pos (by positivity : 0 < 1+L),← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hq hp,hb,hm,hm']

theorem negligible_nat (hγ : 0 < γ) (A B : ℝ) (m : ℕ) :
    Tendsto (fun L : ℝ => exp (A*L+B) * (1+L)^m * exp (-γ*L^2)) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using negligible hγ A B m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
