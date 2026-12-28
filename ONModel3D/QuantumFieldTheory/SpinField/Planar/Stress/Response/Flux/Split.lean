module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Affine

/-! Exact decomposition of the rigid first-order data and the oriented
triangle flux at a root cell. The constant rigid motion cancels, leaving
the symmetric strain, the homogeneous quadratic term and the remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix


variable {v w : Point 2 → Point 2}

theorem angular_add (A B : Differential) : angular (A + B) = angular A + angular B := by
  funext i
  fin_cases i <;> simp [angular] <;> ring

theorem rigid_add (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) :
    rigid (v + w) = rigid v + rigid w := by
  funext x
  have hd := ((hv x).hasFDerivAt.add (hw x).hasFDerivAt).fderiv
  apply Prod.ext
  · simp only [rigid, jet, hd, angular_add, Prod.fst_add, Pi.add_apply, map_add]
    abel
  · simp only [rigid, jet, hd, angular_add, Prod.snd_add, Pi.add_apply]

private theorem continuous_integrand (hv : Continuous v) (x y z : Point 2) :
    Continuous (Function.uncurry (fun s t : ℝ =>
      s * (v (point x y z s t) ⬝ᵥ ((y - x) ⨯₃ (z - x))))) := by
  simp only [dotProduct, point, ray]
  fun_prop

private theorem square_add {f g : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry)
    (hg : Continuous g.uncurry) :
    square (fun s t => f s t + g s t) = square f + square g := by
  rw [square_eq (f := fun s t => f s t + g s t) (hf.add hg), square_eq hf,
    square_eq hg, ← integral_add (square_integrable hf) (square_integrable hg)]
  rfl

theorem triangle_add (hv : Continuous v) (hw : Continuous w) :
    triangle (v + w) = triangle v + triangle w := by
  funext x y z
  simp only [triangle, Pi.add_apply, add_dotProduct, mul_add]
  exact square_add (continuous_integrand hv x y z) (continuous_integrand hw x y z)

def offset (u : Fin 3 → RealTest) (o : Point 2) : Mesh.Chain.Motion :=
  rigid (field u) o - Mesh.Chain.translation (strain u o *ᵥ o)

theorem affine_offset (u : Fin 3 → RealTest) (o x : Point 2) :
    affine (field u) o x = Mesh.Chain.velocity (offset u o) x + strain u o *ᵥ x := by
  rw [affine, affine_field, mulVec_sub]
  simp only [offset, Mesh.Chain.velocity, Mesh.Chain.translation, Prod.fst_sub, Prod.snd_sub,
    sub_zero]
  abel

theorem affine_rigid (u : Fin 3 → RealTest) (o : Point 2) :
    rigid (affine (field u) o) = (fun _ => offset u o) + Mesh.Chain.affineJet (strain u o) := by
  funext x
  apply Prod.ext
  · simp only [rigid, jet, (affine_derivative (field u) o x).fderiv, affine_offset,
      Pi.add_apply, Prod.fst_add, Mesh.Chain.affineJet, Mesh.Chain.translation,
      Mesh.Chain.velocity]
    have he : (offset u o).2 = angular (fderiv ℝ (field u) o) := by
      simp only [offset, Mesh.Chain.translation, Prod.snd_sub, sub_zero, rigid, jet]
    rw [he]
    abel
  · simp only [rigid, jet, (affine_derivative (field u) o x).fderiv, offset, Pi.add_apply,
      Prod.snd_add, Prod.snd_sub, Mesh.Chain.affineJet, Mesh.Chain.translation,
      sub_zero, add_zero]

theorem affine_triangle (u : Fin 3 → RealTest) (o : Point 2) :
    triangle (affine (field u) o) =
      Mesh.Chain.rigidFlux (offset u o) + Mesh.Chain.affineFlux (strain u o) := by
  funext x y z
  have he : triangle (affine (field u) o) x y z =
      (affine (field u) o (Mesh.Chain.centroid x y z) ⬝ᵥ ((y - x) ⨯₃ (z - x))) / 2 :=
    triangle_affine (field u o) o (fderiv ℝ (field u) o).toLinearMap x y z
  rw [he, affine_offset, add_dotProduct, add_div]
  simp [Mesh.Chain.affineFlux, Mesh.Chain.rigidFlux, Mesh.Chain.translation, Mesh.Chain.velocity]

private theorem decompose_velocity (v : Point 2 → Point 2) (o : Point 2) :
    v = affine v o + quadratic v o + remainder v o := by
  funext x
  simp only [Pi.add_apply, remainder]
  abel

theorem decompose_rigid (u : Fin 3 → RealTest) (o : Point 2) :
    rigid (field u) = (fun _ => offset u o) + Mesh.Chain.affineJet (strain u o) +
      rigid (quadratic (field u) o) + rigid (remainder (field u) o) := by
  have ha : Differentiable ℝ (affine (field u) o) :=
    fun x => (affine_derivative _ _ x).differentiableAt
  have hq : Differentiable ℝ (quadratic (field u) o) :=
    fun x => (quadratic_derivative (field_smooth u) o x).differentiableAt
  have hr : Differentiable ℝ (remainder (field u) o) :=
    fun x => (remainder_derivative (field_smooth u) o x).differentiableAt
  conv_lhs => rw [decompose_velocity (field u) o]
  rw [rigid_add (ha.add hq) hr, rigid_add ha hq, affine_rigid]

theorem decompose_flux (u : Fin 3 → RealTest) (o : Point 2) :
    triangle (field u) = Mesh.Chain.rigidFlux (offset u o) + Mesh.Chain.affineFlux (strain u o) +
      triangle (quadratic (field u) o) + triangle (remainder (field u) o) := by
  have ha : Continuous (affine (field u) o) := continuous_iff_continuousAt.mpr
    fun x => (affine_derivative _ _ x).continuousAt
  have hq : Continuous (quadratic (field u) o) := continuous_iff_continuousAt.mpr
    fun x => (quadratic_derivative (field_smooth u) o x).continuousAt
  have hr : Continuous (remainder (field u) o) := continuous_iff_continuousAt.mpr
    fun x => (remainder_derivative (field_smooth u) o x).continuousAt
  conv_lhs => rw [decompose_velocity (field u) o]
  rw [triangle_add (ha.add hq) hr, triangle_add ha hq, affine_triangle]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end
