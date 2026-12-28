module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Jet

/-! The signed area element pairs against the alternating part of
the differential of the axial potential. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical Stress QFTInfra.Foundation Matrix
open Stress.Fixed.Construction.Response.Flux (field differential_field ray)

private theorem alternate (L : Point 2 →L[ℝ] Point 2) (a b : Point 2) :
    (![L (Pi.single 1 1) 2 - L (Pi.single 2 1) 1,
       L (Pi.single 2 1) 0 - L (Pi.single 0 1) 2,
       L (Pi.single 0 1) 1 - L (Pi.single 1 1) 0] : Point 2) ⬝ᵥ (a ⨯₃ b) =
      L a ⬝ᵥ b - L b ⬝ᵥ a := by
  rw [← ward_directional L a, ← ward_directional L b, cross_apply]
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [dotProduct]
  rw [Fin.sum_univ_three,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Pi.add_apply,Pi.smul_apply,Matrix.cons_val,smul_eq_mul]
  ring

theorem jacobian (A : Potential) (p a b : Point 2) :
    field (velocity A) p ⬝ᵥ (a ⨯₃ b) =
      fderiv ℝ (field (axial A)) p a ⬝ᵥ b - fderiv ℝ (field (axial A)) p b ⬝ᵥ a := by
  rw [← alternate,velocity_curl]
  congr 1
  funext i
  fin_cases i <;> simp only [differential_field] <;> rfl

theorem area (x y z : Point 2) (s t : ℝ) :
    ray x y z t ⨯₃ (s • (z - y)) = s • ((y - x) ⨯₃ (z - x)) := by
  have h : z - x = (z-y) + (y-x) := by abel
  rw [ray,h,map_smul,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,cross_self,smul_zero,add_zero,map_add,cross_self,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
