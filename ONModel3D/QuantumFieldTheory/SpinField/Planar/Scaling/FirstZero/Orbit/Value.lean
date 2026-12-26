module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Geometry

/-! At a separated pair of centers the same-sign collision coefficient
is defined before any dilation. The unit-distance reading is recorded
separately, without asserting homogeneity of the higher moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter QFTInfra.Foundation
open Collision.Split (bump)

def reading (μ : FieldLaw 2) (k : ℕ) (x y : Point 2) : ℝ :=
  limUnder atTop (fun n => repeated μ k (bump x n) (bump y n))

def unitReading (μ : FieldLaw 2) (k : ℕ) := reading μ k 0 Pole.tip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
end
