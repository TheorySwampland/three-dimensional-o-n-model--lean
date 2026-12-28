module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.OrderedPower

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! # Two-endpoint charges on one magnetic row -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open QFTInfra.Foundation MeasureTheory

open Insertion

variable {n : ℕ} {p M : ℝ}

namespace TwoPointRow

/-- Relative to the Euclidean kernel in the magnetic estimate, working
in the product supremum norm costs one factor of `2^p` per edge. -/
theorem norm_kernel_le (hp : 0 < p) (u : Point 2) :
    ‖u‖ ^ (-p) ≤ (2:ℝ) ^ p * radius u ^ (-p) := by
  by_cases hu : u = 0
  · simp [hu, radius, Real.zero_rpow (neg_ne_zero.mpr hp.ne')]
  have h := Real.rpow_le_rpow_of_nonpos (Geometry.radius_pos hu)
    (show radius u ≤ 2 * ‖u‖ from Scaling.Collision.Ring.radius_le_two_norm u)
    (neg_nonpos.mpr hp.le)
  have he := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) p)
  rwa [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _), ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul] at he

def row (p : ℝ) (v x : Point 2) (y : Config 2 n) (u : Point 2) : ℝ :=
  1 + ‖u - (x + v)‖ ^ (-p) + ‖u - (x - v)‖ ^ (-p) + ∑ i, ‖u - y i‖ ^ (-p)

/-- Regard both endpoints as extra later vertices in the one-row estimate. -/
theorem row_le (hp : 0 < p) (v x : Point 2) (y : Config 2 n) (u : Point 2) :
    row p v x y u ≤
      (2:ℝ) ^ p * orderedRow (p/2) x (Fin.cons (x+v) (Fin.cons (x-v) y)) u := by
  have hc := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hp.le
  have ht : 0 ≤ (2:ℝ) ^ p * radius (u-x) ^ (-(p/2)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  simp only [row, orderedRow, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    show -2 * (p/2) = -p by ring, mul_add, mul_one, Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => norm_kernel_le hp (u - y i)
  linarith only [ht, hc, h, norm_kernel_le hp (u - (x+v)), norm_kernel_le hp (u - (x-v))]

theorem row_control {ρ : Measure (Point 2)} [IsFiniteMeasure ρ]
    (hp : 0 < p) (hc : OrderedControl (p/2) ρ M)
    (v x : Point 2) (y : Config 2 n) :
    Integrable (row p v x y) ρ ∧
      (∫ u, row p v x y u ∂ρ) ≤ (2:ℝ)^p * (((n+2:ℕ):ℝ)+2) * M := by
  obtain ⟨hi, hb⟩ := hc.row (le_refl (n+2)) x (Fin.cons (x+v) (Fin.cons (x-v) y))
  have hi' := hi.const_mul ((2:ℝ)^p)
  have hs : Integrable (row p v x y) ρ := by
    refine hi'.mono' (by unfold row; fun_prop) (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ row p v x y u from by unfold row; positivity)]
    exact row_le hp v x y u
  refine ⟨hs, (integral_mono hs hi' (row_le hp v x y)).trans ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end TwoPointRow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
