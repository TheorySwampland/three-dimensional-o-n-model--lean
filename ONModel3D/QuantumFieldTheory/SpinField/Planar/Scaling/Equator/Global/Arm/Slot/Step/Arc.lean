module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One frame contains a full dyadic half-shell

For u = l r the horizontal range is (0, 3u/2) and the height
extends 3u on both sides of the tangency. The graph switches from
the circular edge to the straight edge inside the central interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

def arc (r l s : ℝ) := if s < l/2*r then chord r s else r

def patch (d : Side) (p : Pole) (r l : ℝ) : Frame where
  d := d
  p := p
  a := 3*l*r/4
  b := r
  R := 3*l*r/8
  e := l^2*r
  graph x := arc r l (x + 3*l*r/4) - r

variable {d : Side} {p : Pole}

theorem measurable_arc (r l : ℝ) : Measurable (arc r l) :=
  Measurable.ite measurableSet_Iio (continuous_chord r).measurable measurable_const

theorem measurable_patch (d : Side) (p : Pole) (r l : ℝ) :
    Measurable (patch d p r l).graph :=
  ((measurable_arc r l).comp (measurable_id.add_const _)).sub_const _

theorem height (d : Side) (p : Pole) (r l : ℝ) (z : ℂ) :
    (patch d p r l).graph ((patch d p r l).x z) = arc r l (along d z) - r := by
  simp only [patch,Frame.x,sub_add_cancel]

theorem zone_range (hr : 0 < r) (hu : l ≤ 1/4) (hz : z ∈ (patch d p r l).zone) :
    0 < along d z ∧ along d z < 3*l*r/2 ∧ 0 < rise p z ∧ rise p z < 2*r := by
  obtain ⟨hx,hy⟩ := hz
  simp only [patch,Frame.x,Frame.y,abs_lt] at hx hy
  have hm := mul_le_mul_of_nonneg_right hu hr.le
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hx.1,hx.2,hy.1,hy.2,hr,hm]

theorem piece_subset (d : Side) (p : Pole) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/4) :
    piece d p r l ⊆ (patch d p r l).band := by
  intro z hz
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := location hr hz.1
  have he := rise_eq hz
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hl.le) hr.le
  have hh := mul_pos hl hr
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simp only [Frame.x,patch,abs_lt]
    constructor <;> linarith only [hx,hx',hh]
  · simp only [Frame.y,patch,abs_lt]
    constructor <;> linarith only [hy,hy',he,hm,hh]
  · simp only [Frame.x,patch,abs_lt]
    constructor <;> linarith only [hx,hx',hh]
  rw [height,arc,ite_eq_right (not_lt_of_ge hx)]
  simp only [Frame.y,patch,abs_lt]
  constructor <;> linarith only [hy,hy',he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
