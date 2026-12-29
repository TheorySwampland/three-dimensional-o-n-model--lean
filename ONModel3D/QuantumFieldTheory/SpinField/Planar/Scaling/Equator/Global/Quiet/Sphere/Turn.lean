module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Turn.Geometry
import UniqueCFT.Conformal.Kelvin.Jacobian
import Mathlib.MeasureTheory.Function.Jacobian

/-! The Jacobian of the spherical reflection cancels the transformed
stereographic volume density. The pole is a null singleton. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open QFTInfra.Foundation QFTInfra.CFT MeasureTheory Set Real

variable {a x : Point 2}

private def turnDerivative (a x : Point 2) : Point 2 →L[ℝ] Point 2 :=
  (4 + radius a^2) • UniqueCFT.Kelvin.derivative (x-a)

private theorem hasFDerivAt_turn (hx : x ≠ a) :
    HasFDerivAt (turn a) (turnDerivative a x) x := by
  have hi : HasFDerivAt (inversion (d := 2)) (UniqueCFT.Kelvin.derivative (x-a)) (x-a) :=
    UniqueCFT.Kelvin.hasFDerivAt_inv (sub_ne_zero.mpr hx)
  have h := ((hi.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a)).const_smul
    (4+radius a^2)).add_const a
  rw [ContinuousLinearMap.comp_id] at h
  exact h

private theorem abs_det_turn (hx : x ≠ a) :
    |(turnDerivative a x).det| = (factor a x)^3 := by
  have hf : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  change |LinearMap.det ((4+radius a^2) • (UniqueCFT.Kelvin.derivative (x-a)).toLinearMap)| = _
  rw [LinearMap.det_smul, hf, abs_mul, UniqueCFT.Kelvin.abs_det (sub_ne_zero.mpr hx),
    abs_of_nonneg (by positivity), factor, div_eq_mul_inv, mul_pow]
  rfl

theorem integral_turn (a : Point 2) (F : Point 2 → ℝ) :
    (∫ x, weight 3 x * F (turn a x)) = ∫ x, weight 3 x * F x := by
  let U := ({a} : Set (Point 2))ᶜ
  have hs : MeasurableSet U := (measurableSet_singleton a).compl
  have hi : (turn a) '' U = U := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ hx => turn_ne hx) ?_
    intro x hx
    exact ⟨turn a x,turn_ne hx,turn_twice a x⟩
  have hvol : (volume : Measure (Point 2)).restrict U = volume := restrict_compl_singleton a
  have hc := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Point 2)) hs
    (fun x hx => (hasFDerivAt_turn hx).hasFDerivWithinAt)
    (show Function.Involutive (turn a) from turn_twice a).injective.injOn
    (fun x => weight 3 x * F x)
  simp only [hi, hvol, smul_eq_mul] at hc
  refine (integral_congr_ae ?_).trans hc.symm
  filter_upwards [(volume : Measure (Point 2)).ae_ne a] with x hx
  have hw : weight 3 (turn a x) * (factor a x)^3 = weight 3 x := by
    rw [← Real.rpow_natCast]
    exact weight_turn 3 hx
  rw [abs_det_turn hx, ← mul_assoc, mul_comm ((factor a x)^3) (weight 3 (turn a x)), hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
