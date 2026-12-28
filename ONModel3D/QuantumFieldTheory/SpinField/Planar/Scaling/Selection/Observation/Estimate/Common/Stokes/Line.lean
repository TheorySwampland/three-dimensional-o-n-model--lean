module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Definition

/-! A common cutoff preserves antisymmetry on the two orientations
of an edge. Its alternating boundary is therefore a closed flux. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical Stress Stress.Fixed.Construction MeasureTheory QFTInfra.Foundation
open Stress.Fixed.Construction.Response.Flux (field)

def line (A : Potential) (x y : Point 2) : ℝ :=
  ∫ t in (0 : ℝ)..1, field (axial A) (x + t • (y - x)) ⬝ᵥ (y - x)

theorem line_swap (A : Potential) (x y : Point 2) : line A y x = -line A x y := by
  let g := fun t : ℝ => field (axial A) (x + t • (y - x)) ⬝ᵥ (y - x)
  have h := intervalIntegral.integral_comp_sub_left g (a := 0) (b := 1) 1
  rw [sub_self,sub_zero] at h
  change _ = -(∫ t in (0 : ℝ)..1, g t)
  rw [← h,← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have he : x + (1 - t) • (y - x) = y + t • (x - y) := by module
  simp only [g,he]
  rw [← dotProduct_neg,neg_sub]

def cutLine (A : Potential) (x y : Point 2) : ℝ :=
  if radius (x - y) ≤ 1 then line A x y else 0

theorem cutLine_swap (A : Potential) (x y : Point 2) :
    cutLine A y x = -cutLine A x y := by
  rw [cutLine,cutLine,← neg_sub x y,Geometry.radius_neg,line_swap]
  split <;> simp

def boundary (A : Potential) : Mesh.Chain.Flux := Mesh.Chain.edgeFlux (cutLine A)

theorem edgeFlux_closed (A : Potential) : Mesh.Chain.ClosedFlux (Mesh.Chain.edgeFlux (cutLine A)) :=
  Mesh.Chain.edgeFlux_closed (cutLine_swap A)

theorem boundary_closed (A : Potential) : Mesh.Chain.ClosedFlux (boundary A) :=
  edgeFlux_closed A

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
end
