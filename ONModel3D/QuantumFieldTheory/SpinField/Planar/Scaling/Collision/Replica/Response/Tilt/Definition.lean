module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Definition

/-! A folded word in angular variables at full radius. The vertical
field can have either sign at each vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Endpoint.Fold (law first second)
open Endpoint.Fold.Step (insert)

variable {I E : Type} [Fintype I] [Fintype E]

def angle (g : Graph I E) (v : I → ℝ) (p : XY.Charge I) (L : List I) (P : Test I) : ℝ :=
  ∫ z, insert g 1 0 p L z.1 (first 1 z) (second 1 z) * P z.1 (second 1 z) *
    tilt v (XY.doubleAngles I z) ∂law I

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
end
