module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing the loss from the aspect ratio -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Real

theorem absorb {M A B q : ℝ} (hb : 0 ≤ B) (hm : M ≤ B) (hq : 1 ≤ q)
    (ha : 4 * exp q * B ≤ A) :
    M - A * (exp (-q) - exp (-(2*q))) ≤ -B := by
  have hp : 0 ≤ A := (show 0 ≤ 4 * exp q * B by positivity).trans ha
  have h₁ : 2 ≤ exp q := by linarith only [hq, add_one_le_exp q]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (exp_pos (-(2*q))).le
  rw [← exp_add, show q + -(2*q) = -q by ring] at h₂
  have h₃ := mul_le_mul_of_nonneg_right ha (exp_pos (-q)).le
  rw [mul_right_comm (4 * exp q), mul_assoc 4 (exp q), ← exp_add, add_neg_cancel,
    exp_zero, mul_one] at h₃
  linarith only [hm,h₃,mul_le_mul_of_nonneg_left h₂ hp]

theorem power_lower {R N a : ℝ} (hr : exp (N^200) ≤ R) (ha : 0 ≤ a) :
    exp (N^200 * a) ≤ R^a := by
  rw [exp_mul]
  exact rpow_le_rpow (exp_pos _).le hr ha

theorem decay {C N R : ℝ} (hn : 1 ≤ N) (hc : 5*C ≤ N) (hp : 10*(π+4) ≤ N)
    (hr : exp (N^200) ≤ R) :
    C*N^17 - R^(3/10:ℝ) * (exp (-(π*N^137)) - exp (-(2*(π*N^137)))) ≤
      -(R^(1/5:ℝ)) := by
  have hn' : 0 < N := lt_of_lt_of_le zero_lt_one hn
  have hr' : 0 < R := lt_of_lt_of_le (exp_pos _) hr
  have h₁ : C*N^17 ≤ N^200 * (1/5) := by
    have h := pow_le_pow_right₀ hn (by decide : 18 ≤ 200)
    rw [show (18:ℕ)=17+1 from rfl, pow_succ] at h
    linarith only [h,mul_le_mul_of_nonneg_right hc (show 0 ≤ N^17 by positivity)]
  have h₂ : π*N^137 + 4 ≤ N^200 * (1/10) := by
    have h := pow_le_pow_right₀ hn (by decide : 138 ≤ 200)
    rw [show (138:ℕ)=137+1 from rfl, pow_succ] at h
    linarith only [h,one_le_pow₀ (n:=137) hn,
      mul_le_mul_of_nonneg_right hp (show 0 ≤ N^137 by positivity)]
  refine absorb (by positivity) ?_ ?_ ?_
  · exact (h₁.trans (by linarith only [add_one_le_exp (N^200*(1/5))])).trans
      (power_lower hr (by norm_num : (0:ℝ) ≤ 1/5))
  · exact one_le_mul_of_one_le_of_one_le (by linarith only [two_le_pi]) (one_le_pow₀ hn)
  have he : 4 * exp (π*N^137) ≤ R^(1/10:ℝ) := by
    have h₃ : 4 ≤ exp 4 := by linarith only [add_one_le_exp 4]
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact (exp_le_exp.mpr h₂).trans (power_lower hr (by norm_num))
  refine (mul_le_mul_of_nonneg_right he (show 0 ≤ R^(1/5:ℝ) by positivity)).trans_eq ?_
  rw [← rpow_add hr', show (1/10:ℝ)+1/5=3/10 by norm_num]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
