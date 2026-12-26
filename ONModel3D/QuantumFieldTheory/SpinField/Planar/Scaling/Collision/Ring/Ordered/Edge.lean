module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Edge
import Mathlib.Tactic.FieldSimp

/-! Bounds in the two endpoint units on edges of length at least
one quarter of the target radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter NonGaussian Replica
open Harmonic.Spatial (point)

theorem leftUnit_pos (z : UnitFn) (n : ℕ) : 0 < leftUnit z n :=
  div_pos (by norm_num) (spinUnit_pos z n)

theorem rightUnit_pos (z : UnitFn) (Δ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < rightUnit z Δ n r :=
  mul_pos (leftUnit_pos z n) (factor_pos Δ hr)

variable {ν : State} {z : UnitFn} {Δ r : ℝ}

theorem factor_quarter (h : Regular ν z Δ) (hr : 0 < r) :
    factor Δ (r/4) ≤ 16 * factor Δ r := by
  have ht : (4:ℝ) ^ (2 * Δ) ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (show 2 * Δ ≤ 2 by linarith only [h.upper])).trans_eq (by norm_num)
  rw [factor,Real.div_rpow hr.le (by norm_num),neg_mul,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),
    div_inv_eq_mul,factor,neg_mul,mul_comm (r ^ _)]
  exact mul_le_mul_of_nonneg_right ht (Real.rpow_pos_of_pos hr _).le

theorem edge_quarter (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : Site, r/4 ≤ dist (point n i) (point n j) →
      Free.edge ν i j ≤ leftUnit z n * rightUnit z Δ n r / 4 := by
  filter_upwards [edge_bound h hg (by positivity : 0 < r/4)] with n hn i j hij
  have hu := spinUnit_pos z n
  have he : spinUnit z n ^ 2 * (leftUnit z n * rightUnit z Δ n r / 4) =
      256 * factor Δ r := by
    rw [rightUnit,leftUnit]
    field_simp
    ring
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hu),he]
  refine (hn i j hij).trans ?_
  linarith only [factor_quarter h hr,factor_pos Δ hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
