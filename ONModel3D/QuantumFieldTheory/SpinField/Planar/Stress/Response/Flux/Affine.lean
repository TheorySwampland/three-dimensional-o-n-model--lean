module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Green
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The affine part of the velocity contributes the triangle area times
the value at the centroid. This identity also covers rigid rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix


private theorem integral_affine (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, a + t * b) = a + b / 2 := by
  rw [intervalIntegral.integral_add (intervalIntegrable_const)
    ((show Continuous (fun t : ℝ => t * b) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
  simp only [sub_zero, one_smul]
  ring

private theorem square_affine (a b c : ℝ) :
    square (fun s t => s * (a + s * (b + t * c))) = a / 2 + b / 3 + c / 6 := by
  have he (s : ℝ) : (∫ t in (0 : ℝ)..1, s * (a + s * (b + t * c))) =
      s * a + s ^ 2 * (b + c / 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (intervalIntegrable_const) ((show Continuous (fun t : ℝ => s * (b + t * c))
        by fun_prop).intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_affine, sub_zero, one_smul]
    ring
  simp only [square, he]
  rw [intervalIntegral.integral_add
      ((show Continuous (fun s : ℝ => s * a) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun s : ℝ => s ^ 2 * (b + c / 2)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_id, integral_pow]
  push_cast
  ring

theorem triangle_affine (v o : Point 2) (A : Point 2 →ₗ[ℝ] Point 2) (x y z : Point 2) :
    triangle (fun p => v + A (p - o)) x y z =
      ((v + A (Mesh.Chain.centroid x y z - o)) ⬝ᵥ ((y - x) ⨯₃ (z - x))) / 2 := by
  let n := (y - x) ⨯₃ (z - x)
  let a := (v + A (x - o)) ⬝ᵥ n
  let b := A (y - x) ⬝ᵥ n
  let c := A (z - y) ⬝ᵥ n
  have he (s t : ℝ) :
      (v + A (point x y z s t - o)) ⬝ᵥ n = a + s * (b + t * c) := by
    simp only [a, b, c, point, ray, map_add, map_sub, map_smul, add_dotProduct,
      sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  change square (fun s t => s * ((v + A (point x y z s t - o)) ⬝ᵥ n)) = _
  simp_rw [he]
  rw [square_affine]
  simp only [a, b, c, n, Mesh.Chain.centroid, map_add, map_sub, map_smul, add_dotProduct,
    sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

theorem triangle_rigid (X : Mesh.Chain.Motion) (x y z : Point 2) :
    triangle (Mesh.Chain.velocity X) x y z = Mesh.Chain.rigidFlux X x y z := by
  have h := triangle_affine X.1 0 (crossProduct.flip X.2) x y z
  simpa only [sub_zero, LinearMap.flip_apply] using! h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end
