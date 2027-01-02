module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Lever.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the absolute logarithmic cost at the starting scale
from the polynomial in the number of subsequent halvings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Series

open Real
open Cap.Pass (coefficient)
open Twist.Log (loss)
open Refined.Dyadic (step)

variable {a A b q l s t δ : ℝ} {m n : ℕ}

def price (A : ℝ) := 162 * (A * 12^30 + 8) * Projection.budget 31

theorem positive (ha : 0 ≤ A) : 0 ≤ price A :=
  mul_nonneg (by positivity) (Projection.budget_nonneg _)

theorem pay (ha : 0 ≤ A) (s : ℝ) : coefficient A s ≤ price A * loss s 30 := by
  have h₁ : 1+|log (s^12)| ≤ 12*(1+|log s|) := by
    rw [log_pow,abs_mul,Nat.cast_ofNat,abs_of_pos (by norm_num : (0:ℝ) < 12)]
    linarith
  have h₂ : 1 ≤ (1+|log s|)^30 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 30) ha
  rw [mul_pow] at h₃
  unfold coefficient Piece.amount price loss
  rw [mul_right_comm (162 * (A * 12^30 + 8)) (Projection.budget 31)]
  exact mul_le_mul_of_nonneg_right (by linarith only [h₂,h₃]) (Projection.budget_nonneg _)

theorem shift (ht : 0 < t) (m n : ℕ) :
    loss (step t (m+n)) 30 ≤ loss (step t m) 30 * ((n:ℝ)+1)^30 := by
  have hs : step t (m+n) = step t m / 2^n := by rw [step,step,pow_add,div_div]
  rw [hs,loss,loss,← mul_pow,log_div (Dyadic.pos ht m).ne' (by positivity),log_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have hl : |log 2| ≤ 1 := by
    rw [abs_of_nonneg (log_nonneg one_le_two)]
    linarith only [log_le_sub_one_of_pos (two_pos : (0:ℝ) < 2)]
  have hh := abs_sub (log (step t m)) ((n:ℝ)*log 2)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n),
    mul_nonneg (Nat.cast_nonneg n) (abs_nonneg (log (step t m)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Series
end
