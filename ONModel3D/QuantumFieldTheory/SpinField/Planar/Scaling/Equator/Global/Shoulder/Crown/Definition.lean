module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Section

/-! # The large box, the layer to be read and its successive cuts -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Crown

open Set Tent Section
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move
open scoped Topology
open scoped Classical

variable {f p : ℝ → ℝ} {x u d L M K σ : ℝ} {j : ℕ}

def frame (f : ℝ → ℝ) (x d K M : ℝ) := box ⟨x,f x⟩ d (4*factor K M*d)

def cut (f : ℝ → ℝ) (L d M x : ℝ) (n : ℕ) : Set ℂ :=
  {z | z.im < base f L d M x n z.re}

def belt (f : ℝ → ℝ) (L d K M x : ℝ) : Set ℂ :=
  frame f x d K M ∩ {z | graph f L d (-M) x z.re ≤ z.im ∧ z.im < graph f L d M x z.re}

theorem window_frame (f : ℝ → ℝ) (x d K M : ℝ) : Sweep.Window (frame f x d K M) :=
  window_box _ _ _

theorem window_belt (f : ℝ → ℝ) (L d K M x : ℝ) : Sweep.Window (belt f L d K M x) := by
  have hr := Complex.continuous_re.measurable
  have hi := Complex.continuous_im.measurable
  exact inside (window_frame _ _ _ _ _)
    ((measurableSet_le ((measurable_graph _ _ _ _ _).comp hr) hi).inter
      (measurableSet_lt hi ((measurable_graph _ _ _ _ _).comp hr)))

theorem measurable_cut (f : ℝ → ℝ) (L d M x : ℝ) (n : ℕ) :
    MeasurableSet (cut f L d M x n) :=
  measurableSet_lt Complex.continuous_im.measurable
    ((measurable_base f L d M x n).comp Complex.continuous_re.measurable)

theorem isCut (f : ℝ → ℝ) (L d M x : ℝ) (n : ℕ) : Cut (base f L d M x n) (cut f L d M x n) :=
  ⟨measurable_cut _ _ _ _ _ _, fun _ h => h, fun _ h => le_of_lt h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Crown
end
