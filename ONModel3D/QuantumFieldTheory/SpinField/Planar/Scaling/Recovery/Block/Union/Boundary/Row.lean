module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth.Size
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
import Mathlib.Tactic.Linarith

/-! The sum of one nonnegative row bounds the quadratic form on any fixed
lattice board. The symmetry of the two-point function treats both endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary

open MeasureTheory Critical NonGaussian Scaling Filter QFTInfra.Foundation
open Recovery.Smooth (board board_row)
open Block.Smooth (fine fine_le on_board)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : Spacing} {k : ℕ} {A : ℝ}

theorem row_bound (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) (w : Site → ℝ) :
    spinForm ν (board a) w ≤
      144 * slidingConstant * boxSum ν (meshRadius a) * ∑ x ∈ board a, w x ^ 2 := by
  let H := 144 * slidingConstant * boxSum ν (meshRadius a)
  let F (x y : Site) := w x ^ 2 * twoPoint ν (y-x)
  have ht : ∑ x ∈ board a, ∑ y ∈ board a, F x y ≤ H * ∑ x ∈ board a, w x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    unfold F
    rw [← Finset.mul_sum,mul_comm H]
    exact mul_le_mul_of_nonneg_left (board_row hν a hx) (sq_nonneg _)
  have hs : 2 * spinForm ν (board a) w ≤
      ∑ x ∈ board a, ∑ y ∈ board a, (F x y + F y x) := by
    simp only [spinForm,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have he : twoPoint ν (x-y) = twoPoint ν (y-x) := by
      rw [← neg_sub,Threshold.twoPoint_neg hν]
    change 2 * (w x * w y * twoPoint ν (y-x)) ≤ _
    unfold F
    rw [he, ← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (w x - w y)])
      (Threshold.twoPoint_nonneg hν _)
  have hh := Finset.sum_comm (s := board a) (t := board a) (f := fun x y => F y x)
  simp only [Finset.sum_add_distrib] at hs
  rw [hh] at hs
  change spinForm ν (board a) w ≤ H * ∑ x ∈ board a, w x ^ 2
  linarith only [ht,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary
end
