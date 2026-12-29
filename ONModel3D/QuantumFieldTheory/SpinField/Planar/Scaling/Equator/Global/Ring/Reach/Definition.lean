module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Straight
import Mathlib.Tactic.Linarith

/-! # Horizontal rectangles with disjoint successive readings

The length coordinate includes the left edge. The cross section is
open on both sides so each cut meets a locally straight boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Reach

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump

def block (w a b : ℝ) := {z : ℂ | a ≤ z.re ∧ z.re < b ∧ |z.im| < w/2}

theorem window_block (w a b : ℝ) : Sweep.Window (block w a b) := by
  refine ⟨(measurableSet_le measurable_const Complex.measurable_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
      (isOpen_lt Complex.continuous_im.abs continuous_const).measurableSet),
    (Flat.window_room (max (-a) b + 1) (w/2)).bounded.subset ?_⟩
  intro z hz
  exact ⟨abs_lt.mpr ⟨by linarith only [hz.1,le_max_left (-a) b],
    by linarith only [hz.2.1,le_max_right (-a) b]⟩,hz.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Reach
end
