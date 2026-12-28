module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Transport

/-! Stokes' formula for a three-dimensional matrix potential, with
the edge cutoff used by the discrete Ward coefficients. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical Stress QFTInfra.Foundation Matrix
open Stress.Fixed.Construction.Response.Flux (field field_smooth triangle)
open Stress.Fixed.Construction.Mesh.Chain (edgeFlux)

variable (A : Potential) (x y z : Point 2)

theorem stokes :
    triangle (field (velocity A)) x y z = line A y z - line A x z + line A x y := by
  have h := transport (field_smooth (axial A)) x y z
  simp_rw [← jacobian,area,dotProduct_smul,smul_eq_mul] at h
  exact h

theorem boundary_eq_triangle (hxy : radius (x - y) ≤ 1)
    (hxz : radius (x - z) ≤ 1) (hyz : radius (y - z) ≤ 1) :
    boundary A x y z = triangle (field (velocity A)) x y z := by
  rw [stokes]
  simp only [boundary,edgeFlux,cutLine,hxy,hxz,hyz,ite_true]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
