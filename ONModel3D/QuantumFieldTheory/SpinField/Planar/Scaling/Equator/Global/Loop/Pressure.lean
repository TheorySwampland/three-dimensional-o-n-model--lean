module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two velocity-weighted pressure estimates imply a single
geometric majorant. The small arcs pay for the logarithm. Larger
arcs use the strong-source bound only inside its radius range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop

open Filter Set
open scoped Topology

open Real

namespace Pressure

/-- Frame radius at distance `q` from a junction. -/
def radius (q : ℝ) : ℝ := q ^ (24 / 25 : ℝ)

/-- Estimates on a single arc, with the loss exponent fixed to 1/2000. -/
structure Arc (m B C q a : ℝ) : Prop where
  outer : a ≤ C * m ^ (1 / 2000 : ℝ) *
    ((q / radius q + radius q ^ (11 / 10 : ℝ) / q) * log (exp 1 / radius q))
  inner : B * m ^ (-1 / 4 : ℝ) ≤ radius q →
    a ≤ C * m ^ (-1 / 4 + 1 / 2000 : ℝ) * (q / radius q ^ 2 + 1 / q)

variable {m B C q a : ℝ}

theorem le_radius (hq : 0 < q) (hq' : q ≤ 1) : q ≤ radius q := by
  unfold radius
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hq hq'
    (show (24 / 25 : ℝ) ≤ 1 by norm_num)

private theorem outer_bound (hq : 0 < q) (hq' : q ≤ 1) :
    (q / radius q + radius q ^ (11 / 10 : ℝ) / q) * log (exp 1 / radius q) ≤
      250 * q ^ (4 / 125 : ℝ) := by
  have h₁ : q / radius q = q ^ (1 / 25 : ℝ) := by
    unfold radius
    rw [show (1 / 25 : ℝ) = 1 - 24 / 25 by norm_num, rpow_sub hq, rpow_one]
  have h₂ : radius q ^ (11 / 10 : ℝ) / q ≤ q ^ (1 / 25 : ℝ) := by
    unfold radius
    rw [← rpow_mul hq.le, ← rpow_sub_one hq.ne']
    exact rpow_le_rpow_of_exponent_ge hq hq' (by norm_num)
  have h₃ : log (exp 1 / radius q) ≤ 125 * q ^ (-1 / 125 : ℝ) := by
    have hd := log_le_sub_one_of_pos (rpow_pos_of_pos hq (-1 / 125))
    rw [log_rpow hq] at hd
    rw [log_div (exp_pos _).ne' (hq.trans_le (le_radius hq hq')).ne', log_exp,
      radius, log_rpow hq]
    linarith only [hd, log_nonpos hq.le hq']
  have hu : q / radius q + radius q ^ (11 / 10 : ℝ) / q ≤ 2 * q ^ (1 / 25 : ℝ) := by
    rw [h₁, two_mul]
    exact add_le_add le_rfl h₂
  have hR := hq.trans_le (le_radius hq hq')
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm, ← rpow_add hq]
  norm_num

private theorem inner_bound (hq : 0 < q) (hq' : q ≤ 1) :
    q / radius q ^ 2 + 1 / q ≤ 2 * q ^ (-1 : ℝ) := by
  have hu : q / radius q ^ 2 ≤ q / q ^ 2 :=
    div_le_div_of_nonneg_left hq.le (sq_pos_of_pos hq)
      (pow_le_pow_left₀ hq.le (le_radius hq hq') _)
  rw [sq q, div_mul_eq_div_div, div_self hq.ne'] at hu
  rw [rpow_neg_one, two_mul, ← one_div]
  exact add_le_add hu le_rfl

/-- A summable allowance independent of the location of the crossover
scale and of the eventual lower cutoff on the arc lengths. -/
theorem Arc.bound (h : Arc m B C q a) (hm : 1 ≤ m) (hC : 0 ≤ C)
    (hB : B * m ^ (-1 / 4 : ℝ) ≤ m ^ (-1 / 16 : ℝ)) (hq : 0 < q) (hq' : q ≤ 1) :
    a ≤ 250 * C * m ^ (-1 / 1000 : ℝ) * q ^ (1 / 125 : ℝ) := by
  have hm' := zero_lt_one.trans_le hm
  rcases le_total q (m ^ (-1 / 16 : ℝ)) with hs | hs
  · have hsmall : m ^ (1 / 2000 : ℝ) * q ^ (3 / 125 : ℝ) ≤ m ^ (-1 / 1000 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hq.le hs (by norm_num :
        (0 : ℝ) ≤ 3 / 125)) (rpow_pos_of_pos hm' (1 / 2000)).le).trans_eq ?_
      rw [← rpow_mul hm'.le, ← rpow_add hm']
      norm_num
    refine (h.outer.trans (mul_le_mul_of_nonneg_left (outer_bound hq hq')
      (by positivity))).trans ?_
    rw [show (4 / 125 : ℝ) = 3 / 125 + 1 / 125 by norm_num, rpow_add hq]
    calc
      _ = 250 * C * (m ^ (1 / 2000 : ℝ) * q ^ (3 / 125 : ℝ)) * q ^ (1 / 125 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by positivity)
  · have hlarge : m ^ (-1 / 4 + 1 / 2000 : ℝ) * q ^ (-126 / 125 : ℝ) ≤
        m ^ (-1 / 1000 : ℝ) := by
      have hc := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hm' _) hs
        (show (-126 / 125 : ℝ) ≤ 0 by norm_num)
      refine (mul_le_mul_of_nonneg_left hc (rpow_pos_of_pos hm'
        (-1 / 4 + 1 / 2000)).le).trans ?_
      rw [← rpow_mul hm'.le, ← rpow_add hm']
      exact rpow_le_rpow_of_exponent_le hm (by norm_num)
    refine ((h.inner ((hB.trans hs).trans (le_radius hq hq'))).trans
      (mul_le_mul_of_nonneg_left (inner_bound hq hq') (by positivity))).trans ?_
    rw [show q ^ (-1 : ℝ) = q ^ (-126 / 125 : ℝ) * q ^ (1 / 125 : ℝ) by
      rw [← rpow_add hq]
      norm_num]
    calc
      _ = 2 * C * (m ^ (-1 / 4 + 1 / 2000 : ℝ) * q ^ (-126 / 125 : ℝ)) *
          q ^ (1 / 125 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 250) hC)
          hlarge (by positivity) (by positivity)) (by positivity)

end Pressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop
end
