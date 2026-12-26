module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Edge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Cube
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! Axial comparison bounds every edge of a prescribed minimum physical
length. The estimate is uniform in both endpoints and in all finer
dyadic meshes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point unit unit_pos)
open Harmonic.Magnetic (mesh vanishing)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ r : ℝ}

/-- On the first axis the cell index is the integer radius of the box. -/
theorem axial_limit (hg : GridLimit ν z (powerKernel Δ)) (hr : 0 < r) :
    Tendsto (fun n => spinUnit z n ^ 2 * Threshold.axial ν (reach n r))
      atTop (𝓝 (factor Δ r)) := by
  let x : Point 2 := Pi.single 0 r
  have hx : x ≠ 0 := by
    intro he
    exact hr.ne' (by simpa [x] using congrFun he 0)
  have hcell (n : ℕ) : cell (mesh n) x = Pi.single 0 (reach n r : ℤ) := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp only [cell,x,Pi.single_eq_same,reach]
      exact (Int.natCast_floor_eq_floor (div_nonneg hr.le (unit_pos n).le)).symm
    simp [cell,x,hj]
  have hz (n : ℕ) : cell (mesh n) 0 = 0 := by funext j; simp [cell]
  have he : powerKernel Δ x 0 = factor Δ r := by
    simp [powerKernel,Critical.Interaction.radius,x,Pi.single_apply,
      Real.sqrt_sq hr.le,factor]
  have hm : Tendsto mesh atTop atBot := Ratio.tendsto_atBot_of_vanishing (vanishing tendsto_id)
  have ht := (hg.tendsto_grid hx).comp hm
  simpa only [Function.comp_def,grid,hcell,hz,sub_zero,he,spinUnit,Threshold.axial] using ht

private theorem half_factor (h : Regular ν z Δ) (hr : 0 < r) :
    factor Δ (r/2) < 8 * factor Δ r := by
  have ht : (2:ℝ) ^ (2 * Δ) < 8 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two
      (show 2 * Δ ≤ 2 by linarith only [h.upper])).trans_lt (by norm_num)
  rw [factor,Real.div_rpow hr.le zero_le_two,neg_mul,Real.rpow_neg zero_le_two,
    div_inv_eq_mul,factor,neg_mul,mul_comm (r ^ _)]
  exact mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos hr _)

theorem edge_bound (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : Site, r ≤ dist (point n i) (point n j) →
      link ν z n i j ≤ 8 * factor Δ r := by
  filter_upwards [(axial_limit hg (half_pos hr)).eventually_le_const (half_factor h hr)]
    with n hn i j hij
  have hm : i - j ∉ box (reach n (r/2)) := by
    rw [mem_box_reach_iff (half_pos hr).le]
    exact not_le.mpr ((half_lt_self hr).trans_le hij)
  exact (mul_le_mul_of_nonneg_left (Threshold.twoPoint_le_axial_of_notMem h.free hm)
    (sq_nonneg (spinUnit z n))).trans hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
