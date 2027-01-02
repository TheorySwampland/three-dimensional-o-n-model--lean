module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Collar.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Cost
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed integer truncation grows linearly in the modular interval length and gives a dyadic width smaller than the square of its exponential tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation

open Filter Real Set Metric
open Refined.Dyadic (step)
open Boost.Collar (gap)
open scoped Topology

variable {L b r t A P Z : ℝ} {j : ℕ}

def level (L : ℝ) : ℕ := ⌈4*L⌉₊ + 1

theorem lower (L : ℝ) : 4*L ≤ (level L:ℝ) := by
  rw [level,Nat.cast_add,Nat.cast_one]
  exact (Nat.le_ceil (4*L)).trans (le_add_of_nonneg_right zero_le_one)

theorem upper (hL : 0 ≤ L) : (level L:ℝ) ≤ 4*L+2 := by
  rw [level,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ 4*L by positivity)]

theorem tends : Tendsto level atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (n:ℝ)] with L hL
  exact (Nat.cast_le (α := ℝ)).mp (by linarith only [hL,Nat.cast_nonneg (α := ℝ) n,lower L])

theorem width (L : ℝ) (ht : t ∈ Ioo (1:ℝ) 2) :
    step t (level L) ≤ 2 * exp (-L) * exp (-L) := by
  have hh : 2*L ≤ (level L:ℝ)*log 2 := by
    linarith only [lower L,mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) (level L))]
  have hp := exp_le_exp.mpr (neg_le_neg hh)
  rw [exp_neg,exp_natCast_mul,exp_log two_pos,show -(2*L) = -L + -L by ring,exp_add] at hp
  rw [step,div_eq_mul_inv,mul_assoc]
  exact mul_le_mul ht.2.le hp (by positivity) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Truncation
end
