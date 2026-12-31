module

public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Ring

/-! The Jacobian on the punctured complex plane. The inversion is a
positive scalar times an orthogonal reflection at each nonzero point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory EuclideanGeometry
open scoped InnerProductSpace

theorem kelvin_jacobian {y : ℂ} (hy : y ≠ 0) :
    |(fderiv ℝ (EuclideanGeometry.inversion (0 : ℂ) 1) y).det| = (‖y‖^4)⁻¹ := by
  rw [(hasFDerivAt_inversion (R := 1) hy).fderiv,dist_zero_right,sub_zero,one_div]
  change |LinearMap.det ((‖y‖⁻¹ ^ 2) • ((ℝ ∙ y)ᗮ.reflection.toLinearMap))| = _
  rw [LinearMap.det_smul,Complex.finrank_real_complex,Submodule.det_reflection,abs_mul,
    abs_pow,abs_pow,abs_inv,abs_norm,abs_pow,abs_neg,abs_one,one_pow,mul_one]
  rw [← pow_mul,inv_pow]

theorem kelvin_area (g : ℂ → ℂ) :
    (∫ y, g y) = ∫ y : ℂ, (‖y‖^4)⁻¹ • g ((‖y‖^2)⁻¹ • y) := by
  let T := EuclideanGeometry.inversion (0 : ℂ) 1
  have hd (y : ℂ) (hy : y ∈ ({0}ᶜ : Set ℂ)) :
      HasFDerivWithinAt T (fderiv ℝ T y) ({0}ᶜ : Set ℂ) y :=
    (hasFDerivAt_inversion (R := 1) (show y ≠ 0 from hy)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hT : T '' ({0}ᶜ : Set ℂ) = {0}ᶜ := by
    have ht (y : ℂ) (hy : y ≠ 0) : T y ≠ 0 :=
      fun h => hy ((inversion_eq_center one_ne_zero).mp h)
    exact Set.Subset.antisymm (Set.image_subset_iff.mpr (fun y hy => ht y hy))
      (fun y hy => ⟨T y,ht y hy,inversion_involutive 0 one_ne_zero y⟩)
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_singleton (0 : ℂ)).compl hd ((inversion_injective _ one_ne_zero).injOn) g
  rw [hT,restrict_compl_singleton] at he
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [volume.ae_ne (0:ℂ)] with y hy
  dsimp only [T]
  rw [kelvin_jacobian hy]
  simp [EuclideanGeometry.inversion,dist_zero_right,inv_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
end
