module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Definition

/-! The quadratic test combining a two-probe insertion, a double
common-angle charge and one signal of the remaining coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open StatisticalMechanics.PhaseDiagram

def pair {I : Type} (G : ℝ) (i j : I) : Test I :=
  fun u y => (1 - 2 * y i ^ 2) * (1 - 2 * y j ^ 2) + XY.re ((u i / u j) ^ 2) / 2 -
    2 * G * Endpoint.Fold.signal u y i j + G ^ 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
end
