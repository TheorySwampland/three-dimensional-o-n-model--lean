module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed number of magnetic slots changes the exponential constant
in the factorial estimate. The order gain keeps the same exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Order

open Thermal.Dose.Forest
open Real

variable {A B c : ℝ}

private theorem extra (n p : ℕ) :
    size (n+p) ^ (n+p) / (n.factorial : ℝ) ≤
      (exp ((p:ℝ)+1) ^ (p+1)) ^ (n+1) := by
  have hp := size_pos (n+p)
  have hn : size (n+p) ^ n / (n.factorial : ℝ) ≤ exp (size (n+p)) :=
    pow_div_factorial_le_exp _ hp.le n
  have hs : size (n+p) ≤ exp (size (n+p)) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  rw [pow_add,mul_comm, mul_div_assoc]
  refine (mul_le_mul (pow_le_pow_left₀ hp.le hs p) hn (by positivity) (by positivity)).trans ?_
  rw [← pow_succ, pow_right_comm,← exp_natCast_mul,← exp_natCast_mul,← exp_natCast_mul]
  refine exp_le_exp.mpr ?_
  unfold size
  push_cast
  have hi := mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (Nat.cast_nonneg (α:=ℝ) n)
  exact mul_le_mul_of_nonneg_left (by linarith only [hi]) (by positivity)

theorem bound (p : ℕ) (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) :
    ∃ C > (0:ℝ), ∀ n : ℕ,
      A * (B^(n+p) * (size (n+p)^(n+p) * size (n+p)^(-(c * (n+p:ℕ))))) /
        n.factorial ≤ Exclusion.majorant C c n := by
  refine ⟨(1+A) * ((1+B)^(p+1) * exp ((p:ℝ)+1)^(p+1)),by positivity,fun n => ?_⟩
  have h₀ := size_pos (n+p)
  have h₁ : 1 ≤ 1+A := le_add_of_nonneg_right hA.le
  have h₂ : 1 ≤ 1+B := le_add_of_nonneg_right hB.le
  have ha : A ≤ (1+A)^(n+1) :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ h₁ (by omega))
  have hb : B^(n+p) ≤ ((1+B)^(p+1))^(n+1) := by
    rw [←pow_mul]
    exact (pow_le_pow_left₀ hB.le (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ h₂ (by nlinarith))
  have hg : size (n+p) ^ (-(c * (n+p:ℕ))) ≤ (1 + (n:ℝ)) ^ (-(c * n)) := by
    refine (rpow_le_rpow_of_exponent_le (one_le_size _) (neg_le_neg
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right n p)) hc.le))).trans ?_
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add_right (Nat.cast_le.mpr (Nat.le_add_right n p)) 1)
      (neg_nonpos.mpr (by positivity))
  rw [Exclusion.majorant,mul_pow,mul_pow]
  have hq := mul_le_mul (mul_le_mul ha
    (mul_le_mul hb (extra n p) (by positivity) (by positivity)) (by positivity) (by positivity))
    hg (by positivity) (by positivity)
  exact le_trans (by ring_nf; exact le_rfl) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Order
end
