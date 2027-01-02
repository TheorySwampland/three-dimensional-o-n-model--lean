module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dyadic prices become a single exponential in the length of the observation interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation

open Filter Real Set Metric
open Refined.Dyadic (step)
open Boost.Collar (gap)
open scoped Topology

variable {L b r t A P Z : ℝ} {j : ℕ}

theorem price (hZ : 1 ≤ Z) (j : ℕ) :
    ∃ D E : ℝ, 0 < D ∧ 0 < E ∧ ∀ L : ℝ, 0 ≤ L →
      Z^(j * level L) ≤ exp (D*L+E) := by
  let C := (j:ℝ)*log Z
  have hc : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (log_nonneg hZ)
  refine ⟨4*C+1,2*C+1,by positivity,by positivity,fun L hL => ?_⟩
  have hp := zero_lt_one.trans_le hZ
  rw [← exp_log (pow_pos hp (j*level L)),log_pow,Nat.cast_mul,exp_le_exp]
  have hh : (j:ℝ) * (level L:ℝ) * log Z = C * (level L:ℝ) := by unfold C; ring
  rw [hh]
  linarith only [mul_le_mul_of_nonneg_left (upper hL) hc,hL]

theorem refined (hj : 8 ≤ j) (L : ℝ) : level L + 7 ≤ j * level L := by
  have ht := Nat.mul_le_mul_right (level L) hj
  have hh : 1 ≤ level L := by unfold level; omega
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation
end
