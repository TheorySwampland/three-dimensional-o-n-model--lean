module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Split
import Mathlib.Tactic.Linarith

/-! # A straight majorant for the curved tip

One rectangular step absorbs the outer half of the tip.
The smaller half inherits a constant upper threshold on each
of the two margins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

def layout (d : Side) (p : Pole) (r l c : ℝ) : Frame :=
  { patch d p r l with
    e := 2*l^2*r
    graph := fun x => if x < 2*(3*l*r/8)/3 then 0 else -c }

def area (d : Side) (p : Pole) (r l : ℝ) := (patch d p r l).zone

def wall (d : Side) (p : Pole) (r l c : ℝ) :=
  area d p r l ∩ {z | (if along d z < l*r then 0 else -c) ≤ rise p z - r}

def cap (d : Side) (p : Pole) (r l : ℝ) :=
  tip d r l ∩ {z | 0 < rise p z}

def block (d : Side) (p : Pole) (r l : ℝ) :=
  {z | along d z ∈ Ico (l/2*r) (l*r) ∧ rise p z - r ∈ Ico (-(l^2*r)) 0}

theorem layout_test (d : Side) (p : Pole) (hr : 0 < r) (hl : 0 < l)
    (hu : l ≤ 1/64) (hc : c ∈ Icc 0 (4*l^2*r)) : Test (layout d p r l c) := by
  refine ⟨by simp only [layout,patch]; positivity,by simp only [layout]; positivity,
    ?_,-c,?_,fun _ => rfl⟩
  · simp only [layout,patch]
    linarith only [mul_le_mul_of_nonneg_right hu (mul_pos hl hr).le,mul_pos hl hr]
  rw [abs_neg,abs_of_nonneg hc.1]
  simp only [layout]
  linarith only [hc.2,hc.1]

theorem layout_level (d : Side) (p : Pole) (r l c : ℝ) (z : ℂ) :
    (layout d p r l c).graph ((layout d p r l c).x z) =
      if along d z < l*r then 0 else -c := by
  simp only [layout,patch,Frame.x]
  split_ifs <;> first | rfl | linarith

theorem window_area (d : Side) (p : Pole) (r l : ℝ) : Sweep.Window (area d p r l) :=
  Frame.window_zone _

theorem window_cap (d : Side) (p : Pole) (r l : ℝ) : Sweep.Window (cap d p r l) :=
  ⟨(window_tip ..).measurable.inter
    (isOpen_lt continuous_const (rise_continuous p)).measurableSet,
    (window_tip ..).bounded.subset inter_subset_left⟩

theorem window_wall (d : Side) (p : Pole) (r l c : ℝ) : Sweep.Window (wall d p r l c) := by
  have ht : Measurable (fun z => if along d z < l*r then (0:ℝ) else -c) :=
    Measurable.ite (measurableSet_lt (along_continuous d).measurable measurable_const)
      measurable_const measurable_const
  exact ⟨(window_area ..).measurable.inter
    (measurableSet_le ht ((rise_continuous p).sub continuous_const).measurable),
    (window_area ..).bounded.subset inter_subset_left⟩

theorem block_subset (d : Side) (p : Pole) (c : ℝ) (hr : 0 < r) (hl : 0 < l)
    (hu : l ≤ 1/64) : block d p r l ⊆ (layout d p r l c).band := by
  rintro z ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
  have hm := mul_le_mul_of_nonneg_right hu (mul_pos hl hr).le
  have hp := mul_pos hl hr
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simp only [layout,patch,Frame.x,abs_lt]
    constructor <;> linarith only [hx,hx',hp]
  · simp only [layout,patch,Frame.y,abs_lt]
    constructor <;> linarith only [hy,hy',hm,hp]
  · simp only [layout,patch,Frame.x,abs_lt]
    constructor <;> linarith only [hx,hx',hp]
  rw [layout_level,ite_eq_left hx']
  simp only [layout,patch,Frame.y,sub_zero,abs_lt]
  constructor <;> linarith only [hy,hy']

theorem window_block (d : Side) (p : Pole) (hr : 0 < r) (hl : 0 < l)
    (hu : l ≤ 1/64) : Sweep.Window (block d p r l) := by
  have hx := (along_continuous d).measurable
  have hy := ((rise_continuous p).sub (continuous_const (y := r))).measurable
  refine ⟨(hx measurableSet_Ico).inter (hy measurableSet_Ico),
    (window_area d p r l).bounded.subset ?_⟩
  exact (block_subset d p 0 hr hl hu).trans inter_subset_left

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump
end
