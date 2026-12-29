module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Action.Definition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The straight and broken fronts in horizontal coordinates.
The parameter on the outgoing arm is its length along the ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Incidence (Profile region)

def straight (t y : ℝ) := y * cot t

def bend (b N t y : ℝ) :=
  max (y * cot t) ((y * cos (t-b) - N * sin b) / sin (t-b))

def ray (t l : ℝ) := Complex.mk (l*cos t) (l*sin t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path
end
