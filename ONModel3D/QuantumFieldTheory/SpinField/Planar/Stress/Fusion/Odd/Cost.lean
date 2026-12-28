module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Definition

/-!
# A length-dependent normalization

The recursion counts assignments of the remaining legs after two
positive legs are exposed. A neutral packet pays its Wick bound.
This cost is independent of all shell parameters and vanishes from
the final comparison of two exterior readings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Replica hiding pack
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open scoped Topology

def weight (k : ℕ) : ℝ := (k.factorial : ℝ) * 256 ^ k

theorem weight_nonneg (k : ℕ) : 0 ≤ weight k := by unfold weight; positivity

theorem weight_le {j k : ℕ} (h : j ≤ k) : weight j ≤ weight k :=
  mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le h))
    (pow_le_pow_right₀ (by norm_num) h) (by positivity) (by positivity)

def linkCost (k : ℕ) : ℝ := ((k+1).factorial : ℝ) * 256 ^ k

theorem linkCost_nonneg (k : ℕ) : 0 ≤ linkCost k := by unfold linkCost; positivity

def cost : ℕ → ℝ
  | 0 => 1
  | k+1 => 1 + linkCost (k+1) + cost k +
      (2 : ℝ)^(2*(k+1)) * (1 + cost k * weight (k+1))

theorem cost_one (k : ℕ) : 1 ≤ cost k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [cost]
    have hc := zero_le_one.trans ih
    have hw := weight_nonneg (k+1)
    have hl := linkCost_nonneg (k+1)
    exact le_trans (le_trans (le_add_of_nonneg_right hl) (le_add_of_nonneg_right hc))
      (le_add_of_nonneg_right (by positivity))

theorem cost_pos (k : ℕ) : 0 < cost k := zero_lt_one.trans_le (cost_one k)

theorem cost_step (k : ℕ) :
    (2 : ℝ)^(2*(k+1)) * (1 + cost k * weight (k+1)) ≤ cost (k+1) := by
  rw [cost]
  have hc := cost_pos k
  have hl := linkCost_nonneg (k+1)
  exact le_add_of_nonneg_left (by positivity)

theorem cost_mono : Monotone cost := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [cost]
  have hc := cost_pos k
  have hw := weight_nonneg (k+1)
  have hl := linkCost_nonneg (k+1)
  exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem linkCost_le (k : ℕ) : linkCost k ≤ cost k := by
  cases k with
  | zero => simp [linkCost,cost]
  | succ k =>
    rw [cost]
    have hc := cost_pos k
    have hw := weight_nonneg (k+1)
    exact le_trans (le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right hc.le))
      (le_add_of_nonneg_right (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
