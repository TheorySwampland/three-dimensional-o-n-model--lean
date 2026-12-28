module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth.Size
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Energy
import Mathlib.Tactic.Ring

/-! Bound the row factor in physical units on a board large enough for any
specified compact support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary

open MeasureTheory Critical NonGaussian Scaling Filter QFTInfra.Foundation
open Recovery.Smooth (board board_row)
open Block.Smooth (fine fine_le on_board)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : Spacing} {k : ℕ} {A : ℝ}

def constant (k : ℕ) (A : ℝ) := 144 * slidingConstant * (A * Smooth.factor k)^2 * 8

theorem constant_pos (k : ℕ) (hA : 0 < A) : 0 < constant k A := by
  have := slidingConstant_pos
  have := Smooth.factor_pos k
  unfold constant
  positivity

theorem unit_bound (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A)
    (hu : a.val^3 * (z a).val ≤ A * Critical.amplitude ν (meshRadius a)) (k : ℕ) :
    144 * slidingConstant * boxSum ν (meshRadius (fine k a)) *
      (a.val^3 * (z a).val)^2 ≤ constant k A * a.val^3 := by
  let b := fine k a
  let X := boxSum ν (meshRadius b)
  let t := Critical.amplitude ν (meshRadius b)
  have hp := (Threshold.boxSum_pos hν (meshRadius b)).le
  have hs : 0 < (meshRadius b:ℝ) := Nat.cast_pos.mpr (meshRadius_pos b)
  have hm : t ^ 2 * ((meshRadius b:ℝ)^3 * X) = 1 :=
    amplitude_sq_mul (Mesh.input_of_free hν).positive.twoPoint_nonneg (meshRadius_pos b)
  have ht : a.val^3 * (z a).val ≤ A * Smooth.factor k * t := by
    rw [mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left (Smooth.amplitude hν k a) hA.le)
  have hi : t^2 * X = ((meshRadius b:ℝ)⁻¹)^3 := by
    rw [inv_pow,← one_div,eq_div_iff (pow_ne_zero _ hs.ne')]
    refine Eq.trans ?_ hm
    ring
  have hr : (meshRadius b:ℝ)⁻¹ ≤ 2*a.val :=
    (inv_meshRadius_le b).trans (mul_le_mul_of_nonneg_left (fine_le k a) (by norm_num))
  have hc := slidingConstant_pos
  have hX : 0 ≤ X := hp
  have hw := mul_nonneg (pow_nonneg a.property.le 3) (z a).property.le
  change 144 * slidingConstant * X * _ ≤ _
  calc
    _ ≤ 144 * slidingConstant * X * (A * Smooth.factor k * t)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw ht 2) (by positivity)
    _ = 144 * slidingConstant * (A * Smooth.factor k)^2 * ((meshRadius b:ℝ)⁻¹)^3 := by
      rw [← hi]
      ring
    _ ≤ 144 * slidingConstant * (A * Smooth.factor k)^2 * (2*a.val)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 3) (by positivity)
    _ = _ := by unfold constant; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Boundary
end
