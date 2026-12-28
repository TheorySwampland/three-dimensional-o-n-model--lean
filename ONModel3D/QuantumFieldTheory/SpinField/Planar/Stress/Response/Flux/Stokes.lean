module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Green

/-! Stokes' identity for the stream-function velocity. The parametrization
remains valid if vertices coincide or lie on the same line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix


variable (ψ : RealTest) (x y z : Point 2)

private def dS (s t : ℝ) : ℝ :=
  fderiv ℝ ψ (point x y z s t) (ray x y z t) * (s * (z - y) 2) +
    ψ (point x y z s t) * (z - y) 2

private def dT (s t : ℝ) : ℝ :=
  fderiv ℝ ψ (point x y z s t) (s • (z - y)) * ray x y z t 2 +
    ψ (point x y z s t) * (z - y) 2

private theorem deriv_S (s t : ℝ) :
    HasDerivAt (fun u => ψ (point x y z u t) * (u * (z - y) 2))
      (dS ψ x y z s t) s := by
  have hp : HasDerivAt (fun u => point x y z u t) (ray x y z t) s := by
    simpa only [point, one_smul] using
      (((hasDerivAt_id' s).smul_const (ray x y z t)).const_add x)
  have h := ψ.differentiableAt.hasFDerivAt.comp_hasDerivAt s hp
  simpa only [dS, Function.comp_def, one_mul] using! h.mul ((hasDerivAt_id' s).mul_const
    ((z - y) 2))

private theorem deriv_T (s t : ℝ) :
    HasDerivAt (fun u => ψ (point x y z s u) * ray x y z u 2)
      (dT ψ x y z s t) t := by
  have hr : HasDerivAt (ray x y z) (z - y) t := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' t).smul_const (z - y)).const_add (y - x))
  have hp : HasDerivAt (point x y z s) (s • (z - y)) t :=
    (hr.const_smul s).const_add x
  have h := ψ.differentiableAt.hasFDerivAt.comp_hasDerivAt t hp
  exact h.mul ((hasDerivAt_pi.mp hr) 2)

private theorem continuous_dS : Continuous (dS ψ x y z).uncurry := by
  have hc := (ψ.smooth ⊤).continuous_fderiv (by simp)
  have hf := ψ.continuous
  unfold dS Function.uncurry point ray
  fun_prop

private theorem continuous_dT : Continuous (dT ψ x y z).uncurry := by
  have hc := (ψ.smooth ⊤).continuous_fderiv (by simp)
  have hf := ψ.continuous
  unfold dT Function.uncurry point ray
  fun_prop

private theorem jacobian (L : Point 2 →L[ℝ] ℝ) (a b : Point 2) :
    (![L (Pi.single 1 1), -L (Pi.single 0 1), 0] : Point 2) ⬝ᵥ (a ⨯₃ b) =
      L a * b 2 - L b * a 2 := by
  rw [← ward_directional L a, ← ward_directional L b, cross_apply, Matrix.vec3_dotProduct]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val, smul_eq_mul]
  ring

private theorem curl_formula (s t : ℝ) :
    s * (field (velocity ψ) (point x y z s t) ⬝ᵥ ((y - x) ⨯₃ (z - x))) =
      dS ψ x y z s t - dT ψ x y z s t := by
  let L := fderiv ℝ ψ (point x y z s t)
  have he : field (velocity ψ) (point x y z s t) =
      ![L (Pi.single 1 1), -L (Pi.single 0 1), 0] := by
    funext i
    fin_cases i <;> rfl
  rw [he, jacobian]
  dsimp only [dS, dT, L]
  generalize fderiv ℝ ψ (point x y z s t) = B
  simp only [ray, map_add, map_smul, map_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem stokes :
    triangle (field (velocity ψ)) x y z = line ψ y z - line ψ x z + line ψ x y := by
  let a (s t : ℝ) := ψ (point x y z s t) * (s * (z - y) 2)
  let b (s t : ℝ) := ψ (point x y z s t) * ray x y z t 2
  have ha (t : ℝ) : a 1 t - a 0 t = ψ (y + t • (z - y)) * (z - y) 2 := by
    simp only [a, point, one_smul, zero_mul, mul_zero, sub_zero, one_mul]
    rw [ray, ← add_assoc, show x + (y - x) = y by abel]
  have hb₁ (s : ℝ) : b s 1 = ψ (x + s • (z - x)) * (z - x) 2 := by
    have he : ray x y z 1 = z - x := by unfold ray; rw [one_smul]; abel
    simp only [b, point, he]
  have hb₀ (s : ℝ) : b s 0 = ψ (x + s • (y - x)) * (y - x) 2 := by
    simp only [b, point, ray, zero_smul, add_zero]
  have hi (w : Point 2) :
      IntervalIntegrable (fun s : ℝ => ψ (x + s • (w - x)) * (w - x) 2) volume 0 1 :=
    ((ψ.continuous.comp (show Continuous (fun s : ℝ => x + s • (w - x))
      by fun_prop)).mul continuous_const).intervalIntegrable _ _
  unfold triangle
  simp_rw [curl_formula]
  have h := green (a := a) (b := b) (continuous_dS ψ x y z) (continuous_dT ψ x y z)
    (deriv_S ψ x y z) (deriv_T ψ x y z)
  simp only [square, ha, hb₁, hb₀, intervalIntegral.integral_sub (hi z) (hi y)] at h
  rw [h, line, line, line]
  ring

theorem boundary_eq_triangle (hxy : radius (x - y) ≤ 1)
    (hxz : radius (x - z) ≤ 1) (hyz : radius (y - z) ≤ 1) :
    boundary ψ x y z = triangle (field (velocity ψ)) x y z := by
  rw [stokes]
  simp only [boundary, Mesh.Chain.edgeFlux, cutLine, hxy, hxz, hyz, ite_true]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end
