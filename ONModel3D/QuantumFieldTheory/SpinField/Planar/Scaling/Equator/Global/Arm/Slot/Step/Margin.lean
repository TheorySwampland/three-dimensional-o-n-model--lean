module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Frame
import Mathlib.Tactic.Linarith

/-! # Exact derivatives on the two margins

The circular margin has derivative evaluated in the tangential
coordinate. The straight margin has derivative zero, including at
the endpoints of its closed interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {s : ℝ}

theorem left_range (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/4)
    (hx : s ∈ Icc (-(2*(3*l*r/8))) (-(3*l*r/8))) :
    s + 3*l*r/4 ∈ Icc 0 (r/2) := by
  constructor <;> linarith only [hx.1,hx.2,mul_pos hl hr,
    mul_le_mul_of_nonneg_right hu hr.le,hr]

theorem left_at (d : Side) (p : Pole) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/4)
    (hx : s ∈ Icc (-(2*(3*l*r/8))) (-(3*l*r/8))) :
    HasDerivAt (patch d p r l).graph (slope r (s + 3*l*r/4)) s := by
  have h := ((slope_at hr (left_range hr hl hu hx)).comp s
    ((hasDerivAt_id' s).add_const (3*l*r/4))).sub_const r
  rw [mul_one] at h
  refine h.congr_of_eventuallyEq ?_
  have ht : s < l/2*r - 3*l*r/4 := by linarith only [hx.2,mul_pos hl hr]
  filter_upwards [Iio_mem_nhds ht] with x h'
  simp only [patch,arc,Function.comp_apply,ite_eq_left (lt_sub_iff_add_lt.mp h')]

theorem right_at (d : Side) (p : Pole) (hr : 0 < r) (hl : 0 < l)
    (hx : s ∈ Icc (3*l*r/8) (2*(3*l*r/8))) :
    HasDerivAt (patch d p r l).graph 0 s := by
  refine (hasDerivAt_const s (r-r)).congr_of_eventuallyEq ?_
  have ht : l/2*r - 3*l*r/4 < s := by linarith only [hx.1,mul_pos hl hr]
  filter_upwards [Ioi_mem_nhds ht] with x h'
  have hm : ¬ x + 3*l*r/4 < l/2*r := not_lt_of_ge (sub_lt_iff_lt_add.mp h').le
  simp only [patch,arc,ite_eq_right hm]

theorem height_bound (d : Side) (p : Pole) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/4)
    (hx : |s| ≤ 2*(patch d p r l).R) :
    |(patch d p r l).graph s| ≤ (patch d p r l).R/2 := by
  simp only [patch,abs_le] at hx
  change |arc r l (s + 3*l*r/4) - r| ≤ (3*l*r/8)/2
  rw [arc]
  split_ifs with h
  · have hm : s + 3*l*r/4 ∈ Icc 0 (r/2) :=
      ⟨by linarith only [hx.1],by linarith only [h,mul_le_mul_of_nonneg_right hu hr.le,hr]⟩
    apply le_of_mul_le_mul_right _ hr
    have hh := (chord_error hr hm).trans (pow_le_pow_left₀ hm.1 h.le 2)
    linarith only [hh,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu hl.le) (sq_nonneg r),
      mul_pos hl (sq_pos_of_pos hr)]
  rw [sub_self,abs_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
