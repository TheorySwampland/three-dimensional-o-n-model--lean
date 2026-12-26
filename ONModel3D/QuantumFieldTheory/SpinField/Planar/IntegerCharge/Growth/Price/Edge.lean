module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Contract
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Cube

/-! A single axial limit gives a uniform bound for all lattice edges
with a fixed positive separation on the chosen tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter NonGaussian
open Harmonic.Spatial (point)
open Scaling.Collision.Ring (reach spinUnit link mem_box_reach_iff)
open Scaling.FirstZero.Return (Tail)

variable {ν : History.State} {U : Tail} {r : ℝ}

theorem edge_bound (A : Sample.Family ν) (h : Shape (profile A U)) (hr : 0 < r) :
    ∀ᶠ n in (U.val : Filter ℕ), ∀ i j : Site, r ≤ dist (point n i) (point n j) →
      link ν A.z n i j ≤ 8 * envelope (profile A U) r := by
  have hh : profile A U (r/2) ≤ 4 * envelope (profile A U) r := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (half_pos hr))).mp
    exact (h.point_le (half_pos hr) (half_le_self hr.le)).trans_eq (by ring)
  have ht : profile A U (r/2) < 8 * envelope (profile A U) r := by
    linarith only [hh,h.envelope_pos hr]
  filter_upwards [(axial_limit A U (half_pos hr)).eventually_le_const ht] with n hn i j hij
  have hm : i - j ∉ box (reach n (r/2)) := by
    rw [mem_box_reach_iff (half_pos hr).le]
    exact not_le.mpr ((half_lt_self hr).trans_le hij)
  exact (mul_le_mul_of_nonneg_left (Threshold.twoPoint_le_axial_of_notMem A.calibrate.free hm)
    (sq_nonneg (spinUnit A.z n))).trans hn

theorem edge_quarter (A : Sample.Family ν) (h : Shape (profile A U)) (hr : 0 < r) :
    ∀ᶠ n in (U.val : Filter ℕ), ∀ i j : Site, r/4 ≤ dist (point n i) (point n j) →
      link ν A.z n i j ≤ 256 * envelope (profile A U) r := by
  filter_upwards [edge_bound A h (by positivity : 0 < r/4)] with n hn i j hij
  refine (hn i j hij).trans ?_
  linarith only [h.factor4 hr,h.envelope_pos hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
