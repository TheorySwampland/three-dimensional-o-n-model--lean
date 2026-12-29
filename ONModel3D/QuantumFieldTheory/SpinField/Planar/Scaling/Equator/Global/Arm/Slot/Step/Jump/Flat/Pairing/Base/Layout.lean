module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Straight
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)

def left (W M H : ℝ) := bottom M H ∩ {z : ℂ | z.re ≤ -W}

def right (W M H : ℝ) := bottom M H ∩ {z : ℂ | W ≤ z.re}

theorem window_left (W M H : ℝ) : Sweep.Window (left W M H) :=
  ⟨(window_bottom M H).measurable.inter (measurableSet_le Complex.measurable_re measurable_const),
    (window_bottom M H).bounded.subset inter_subset_left⟩

theorem window_right (W M H : ℝ) : Sweep.Window (right W M H) :=
  ⟨(window_bottom M H).measurable.inter (measurableSet_le measurable_const Complex.measurable_re),
    (window_bottom M H).bounded.subset inter_subset_left⟩

variable {W M H : ℝ}

theorem whole (hm : W < M) (H : ℝ) :
    bottom W H ∪ (left W M H ∪ right W M H) = bottom M H := by
  ext z
  simp only [left,right,bottom,room,mem_inter_iff,mem_union,mem_ofPred_eq,abs_lt]
  grind

theorem disjoint_left_bar (W R e M H : ℝ) : Disjoint (bar R e) (left W M H) :=
  disjoint_left.mpr fun _ h h' => h.2.1.not_gt h'.1.2

theorem disjoint_right_bar (W R e M H : ℝ) : Disjoint (bar R e) (right W M H) :=
  disjoint_left.mpr fun _ h h' => h.2.1.not_gt h'.1.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
