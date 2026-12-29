module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Deformation
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Algebra.Module.Determinant

/-! The Jacobian of the time-dependent aperture consists of its
physical cubic volume and the single directional derivative of the
vertical clock. The clock controls invertibility everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff
open Delete.Exterior.Shell (base base_smooth cutoff)

variable {o : Point 2} {r t : ℝ}

theorem bare : (base : Point 2 → ℝ) = cutoff ∅ := by
  ext
  simp [cutoff]

theorem tangent (o : Point 2) (r t : ℝ) (y w : Point 2) :
    fderiv ℝ (travel o r t) y w =
      r • w + (t * (-fderiv ℝ base y w)) • axis 2 := by
  have hb := ((base_smooth (E := Point 2)).differentiable (by simp) y).hasFDerivAt
  have ha := ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).const_add o
  have hv := ((hb.const_sub 1).const_mul t).smul_const (axis (d := 2) 2)
  have he := (ha.add hv).fderiv
  exact DFunLike.congr_fun he w

theorem tangent_matrix (o : Point 2) (r t : ℝ) (y : Point 2) (i j : Fin 3) :
    LinearMap.toMatrix' (fderiv ℝ (travel o r t) y).toLinearMap i j =
      (r • axis (d := 2) j + (t * (-fderiv ℝ base y (axis j))) • axis (d := 2) 2 : Point 2) i := by
  exact congrFun (tangent o r t y (axis j)) i

theorem Deformation.jacobian (h : Deformation r t) (o y : Point 2) :
    (fderiv ℝ (travel o r t) y).det = r^3 * (1+t*component r⁻¹ ∅ y 2) := by
  have hr := h.positive
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix',Matrix.det_fin_three]
  simp only [tangent_matrix,component,← bare]
  simp [axis]
  field_simp

theorem Deformation.det_pos (h : Deformation r t) (o y : Point 2) :
    0 < (fderiv ℝ (travel o r t) y).det := by
  rw [h.jacobian]
  exact mul_pos (pow_pos h.positive _) (h.slope y)

theorem Deformation.differential (h : Deformation r t) (o y : Point 2) :
    ∃ D : Point 2 ≃L[ℝ] Point 2, HasFDerivAt (travel o r t)
      (D : Point 2 →L[ℝ] Point 2) y := by
  let L := fderiv ℝ (travel o r t) y
  have hu : IsUnit L.toLinearMap.det := isUnit_iff_ne_zero.mpr (h.det_pos o y).ne'
  let D := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have he : (D : Point 2 →L[ℝ] Point 2) = L := by
    apply ContinuousLinearMap.ext
    intro z
    exact LinearMap.equivOfIsUnitDet_apply hu z
  refine ⟨D,?_⟩
  rw [he]
  exact ((travel_smooth o r t).differentiable (by simp) y).hasFDerivAt

def returnTo (o : Point 2) (r t : ℝ) := Function.invFun (travel o r t)

theorem Deformation.bijective (h : Deformation r t) (o : Point 2) :
    Function.Bijective (travel o r t) := by
  obtain ⟨F,hF⟩ := h.homeo o
  rw [← hF]
  exact F.bijective

theorem Deformation.left (h : Deformation r t) (o y : Point 2) :
    returnTo o r t (travel o r t y) = y :=
  Function.leftInverse_invFun (h.bijective o).1 y

theorem Deformation.right (h : Deformation r t) (o y : Point 2) :
    travel o r t (returnTo o r t y) = y :=
  Function.rightInverse_invFun (h.bijective o).2 y

theorem Deformation.smooth_return (h : Deformation r t) (o : Point 2) :
    ContDiff ℝ ∞ (returnTo o r t) := by
  obtain ⟨F,hF⟩ := h.homeo o
  have he : ⇑F.symm = returnTo o r t := by
    funext y
    apply (h.bijective o).1
    rw [h.right,← hF,F.apply_symm_apply]
  choose D hD using h.differential o
  rw [← he]
  apply F.contDiff_symm (f₀' := D)
  · rw [hF]
    exact hD
  rw [hF]
  exact travel_smooth _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
