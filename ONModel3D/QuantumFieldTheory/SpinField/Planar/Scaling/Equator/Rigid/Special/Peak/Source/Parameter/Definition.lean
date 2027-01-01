module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Arrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Sensor

/-! A uniform bound for a finite list of derivatives of the
magnetic correction, normalized at its physical size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Parameter

open Real
open Equator.Quiet.Profile.Insertion (Frame)

def DriftBound (F : Frame) (a M C η : ℝ) (m : ℕ) :=
  ∀ t : ℝ, |t| ≤ M/2 → ∀ j : ℕ, 0 < j → j ≤ m →
    |iteratedDeriv j (gap F a t) t| ≤ C * exp (η*|t|)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Parameter
end
