module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Price.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb both residuals, including the squared norm of
the exterior action. The remaining error is bounded uniformly
after multiplying by the sixth power of the preparation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Price

open Real

def cost (k : ℕ) (A C D : ℝ) := 1 + C*A^3 + 36*C + (k:ℝ)*D

variable {k : ℕ} {s A C D x y g : ℝ}

theorem cost_one (k : ℕ) (ha : 1 ≤ A) (hc : 0 < C) (hd : 0 < D) :
    1 ≤ cost k A C D := by
  have hp := zero_lt_one.trans_le ha
  unfold cost
  linarith only [mul_pos hc (pow_pos hp 3),hc,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd.le]

theorem residual (hs : 1 ≤ s) :
    s^6 * (exp (4*(2*s)^16)^2 * exp (-(loss s))) ≤ 1 := by
  rw [pow_two (exp _),← exp_add,← exp_add,
    show 4*(2*s)^16 + 4*(2*s)^16 + -(loss s) = -(s^16) by unfold loss budget; ring,
    exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  exact (pow_le_pow_right₀ hs (by decide : 6 ≤ 16)).trans
    (by linarith only [add_one_le_exp (s^16)])

theorem absorb (hs : 1 ≤ s) (ha : 1 ≤ A) (hc : 0 < C) (hd : 0 < D)
    (hy : 0 ≤ y) (hy' : y ≤ exp (4*(2*s)^16))
    (h : g ≤ C*(A*s^8)^3*x^2 +
      (3*(2*exp (4*(2*s)^16)))^2 * (C*exp (-(loss s))) +
      (k:ℝ) * (y^2 * (D*exp (-(loss s))))) :
    s^6 * g ≤ cost k A C D * (s^30*x^2 + 1) := by
  have hp := zero_lt_one.trans_le ha
  have ht := zero_lt_one.trans_le hs
  have h₀ := residual hs
  have h₁ : s^6 * (y^2 * exp (-(loss s))) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hy hy' 2) (exp_pos _).le) (pow_nonneg ht.le _)).trans h₀
  have h₂ : 0 ≤ (1 + 36*C + (k:ℝ)*D) * (s^30*x^2) := by positivity
  have h₃ : 0 ≤ 1 + C*A^3 := by positivity
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg ht.le 6),h₂,h₃,
    mul_le_mul_of_nonneg_left h₀ hc.le,mul_le_mul_of_nonneg_left h₁
      (by positivity : 0 ≤ (k:ℝ)*D)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Price
end
