module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At the selected level the operator cost fits under the allowed
tail budget and the quarter approximation has Gaussian accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter Set Real
open scoped Topology

variable {d L B γ : ℝ} {N : ℕ}

open Cone (level fee)

private theorem constant (B : ℝ) : ∀ᶠ L : ℝ in atTop, B ≤ exp (L^2/8) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (8*B)] with L hL hb
  nlinarith only [hL,hb,add_one_le_exp (L^2/8)]

theorem cost (hd : 0 ≤ d) (hB : 0 ≤ B) (hN : 16*(1+d) ≤ N) :
    ∀ᶠ L : ℝ in atTop,
      B*level (index d L)^d ≤ exp (L^2/4) ∧
      B*level (index d L)^(d-(N:ℝ)) ≤ exp (-(L^2)) := by
  filter_upwards [constant B,constant (B*2^d)] with L h₁ h₂
  obtain ⟨hl,hu⟩ := bracket hd L
  constructor
  · refine (mul_le_mul_of_nonneg_left (rpow_le_rpow ((exp_pos _).le.trans hl) hu hd) hB).trans ?_
    rw [mul_rpow zero_le_two (exp_pos _).le,← exp_mul,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (rate_cost hd) (sq_nonneg L)]
  have hn : d-(N:ℝ) ≤ 0 := by linarith only [hN,hd]
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (exp_pos _) hl hn) hB).trans ?_
  rw [← exp_mul]
  refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (rate_error hd hN) (sq_nonneg L),sq_nonneg L]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
