module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Tactic.Positivity

/-! The chart domain carries the product norm. Conjugate a radius
similarity to an isometry of Euclidean three-space before computing
its absolute determinant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point)
open Filter MeasureTheory
open Stress.Geometry (continuous_radius radius_smul)
open scoped Topology

theorem radius_det (L : Point 2 →L[ℝ] Point 2) {a : ℝ} (ha : 0 < a)
    (h : ∀ v, QFTInfra.Foundation.radius (L v) = a * QFTInfra.Foundation.radius v) : |L.det| = a^3 := by
  let e : Point 2 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := (WithLp.linearEquiv 2 ℝ (Point 2)).symm
  have he (v : Point 2) : ‖e v‖ = QFTInfra.Foundation.radius v := by
    change ‖WithLp.toLp 2 v‖ = _
    simp [QFTInfra.Foundation.radius,EuclideanSpace.norm_eq]
  let M := a⁻¹ • L.toLinearMap
  let T := e.toLinearMap.comp (M.comp e.symm.toLinearMap)
  have ht (w : EuclideanSpace ℝ (Fin 3)) : ‖T w‖ = ‖w‖ := by
    obtain ⟨v,rfl⟩ := e.surjective w
    change ‖e (a⁻¹ • L (e.symm (e v)))‖ = ‖e v‖
    rw [e.symm_apply_apply,he,he,radius_smul (inv_pos.mpr ha).le,h,inv_mul_cancel_left₀ ha.ne']
  let i : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toLinearMap := T, norm_map' := ht }
  have hi : |T.det| = 1 := (LinearMap.normDet_eq_abs_det T).symm.trans i.normDet_eq_one
  have h₁ : |M.det| = 1 := by rwa [← LinearMap.det_conj M e]
  have hf : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  unfold M at h₁
  rw [LinearMap.det_smul,hf,abs_mul,abs_of_pos (pow_pos (inv_pos.mpr ha) _),
    inv_pow] at h₁
  exact ((inv_mul_eq_one₀ (pow_ne_zero 3 ha.ne')).mp h₁).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
