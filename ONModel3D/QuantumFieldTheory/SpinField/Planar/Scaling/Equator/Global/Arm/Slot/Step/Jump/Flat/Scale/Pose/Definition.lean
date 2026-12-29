module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path.Definition
public import UniqueCFT.Entropy.Repair.Reverse

/-! The original elbow and its tangent coordinates. Removing the
horizontal seam matches the open fronts at every finite height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Pose

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {S : Finset Sweep.Site → ℝ} {M b N t A r l : ℝ}

def body (b N t r : ℝ) := {z : ℂ |
  -r - tan (t-b) * z.im < z.re ∧
  (z.im < 0 ∨ (z.im < z.re*tan t ∧ z.im*cos (t-b) - z.re*sin (t-b) < N*sin b)) ∧
  z.im ≠ 0}

def H (S : Finset Sweep.Site → ℝ) (b r N t l : ℝ) :=
  inside S (body b N t r) (Path.ray t l)

def chart (b N t r : ℝ) := {z : ℂ |
  -r*cos (t-b) < z.re*cos b - z.im*sin b ∧
  z.im < max 0 (-z.re * tan t) ∧ z.im < (N-z.re)*tan b}

theorem measurable_chart (b N t r : ℝ) : MeasurableSet (chart b N t r) :=
  (measurableSet_lt measurable_const ((Complex.measurable_re.mul_const _).sub
    (Complex.measurable_im.mul_const _))).inter
    ((measurableSet_lt Complex.measurable_im
      (measurable_const.max (Complex.measurable_re.neg.mul_const _))).inter
      (measurableSet_lt Complex.measurable_im ((measurable_const.sub
        Complex.measurable_re).mul_const _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Pose
end
