module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Straight

/-! A closed-cell mask retains a shared edge exactly when both colours are present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump

def line (h : ℝ) (b : ℤ → Prop) (y : ℝ) : Prop :=
  ∀ i : ℤ, -1 ≤ i → i ≤ 1 → |y-(i:ℝ)*h| ≤ h/2 → b i

def cells (w h : ℝ) (b : ℤ → ℤ → Prop) : Set ℂ :=
  {z | |z.re| < 3*w/2 ∧ |z.im| < 3*h/2 ∧ line w (fun i => line h (b i) z.im) z.re}

def center (w h : ℝ) : Set ℂ := {z | |z.re| < w/2 ∧ |z.im| < h/2}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid
end
