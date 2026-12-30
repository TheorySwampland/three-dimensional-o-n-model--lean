module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Anchor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Special
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-! The derivative of a transported primary weight is given by the
divergence of the cap velocity at the moving position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open Critical QFTInfra.Foundation QFTInfra.CFT
open Planar.Stress.Geometry (radius_pos)
open Planar.Stress.WardFlux
open Thermal.Exclusion.Delete.Exterior
open scoped ContDiff

variable {S : ℝ} {x : Point 2}

theorem velocity_rate (Δ S : ℝ) (y : Point 2) :
    primaryRate Δ (Shell.velocity S) y = 2 * Δ * S⁻¹ * y 2 := by
  change Δ / 3 * ∑ i, jac (S⁻¹ • (fun z => specialField z 2)) y i i = _
  simp only [Single.Killing.jac_smul (special_smooth 2), jac_special,
    specialFrame, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Fin.sum_univ_three, ite_true]
  ring

private theorem square_deriv (S : ℝ) (x : Point 2) (t : ℝ) :
    HasDerivAt (fun r => radius (inversion x + offset S r) ^ 2)
      (-S⁻¹ * (2 * (inversion x + offset S t) 2)) t := by
  let z := inversion x + offset S t
  have hs : ContDiff ℝ ∞ (fun z : Point 2 => radius z ^ 2) :=
    StressTensor.Charge.Window.radius_square_smooth
  have he : fderiv ℝ (fun w : Point 2 => radius w ^ 2) z (axis 2) = 2 * z 2 := by
    simpa only [id_eq, deriv_id', one_mul] using!
      StressTensor.Charge.Window.radial_partial (χ := id) contDiff_id z 2
  have hd := (hs.differentiable (by simp) z).hasFDerivAt
  refine (hd.comp_hasDerivAt t (translate_deriv S x t)).congr_deriv ?_
  rw [map_smul, he, smul_eq_mul]

private theorem weight_power (z : Point 2) (Δ : ℝ) :
    radius z ^ (2 * -Δ) = (radius z ^ 2) ^ (-Δ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ radius z from Real.sqrt_nonneg _)]
  norm_num

theorem factor_deriv (Δ : ℝ) (_hS : 0 < S) (hx : x 0 ≠ 0) (t : ℝ) :
    HasDerivAt (fun r => factor Δ S r x)
      (factor Δ S t x * primaryRate Δ (Shell.velocity S) (Cap.transport S t x)) t := by
  let z := inversion x + offset S t
  have hz : 0 < radius z := radius_pos (shifted_ne S hx t)
  have h₂ : radius z ^ 2 ≠ 0 := pow_ne_zero 2 hz.ne'
  have h := ((square_deriv S x t).rpow_const (p := -Δ) (Or.inl h₂)).const_mul
    (radius x ^ (2 * -Δ))
  refine (h.congr_of_eventuallyEq (.of_forall fun r => ?_)).congr_deriv ?_
  · exact congrArg (radius x ^ (2 * -Δ) * ·) (weight_power _ _)
  rw [factor, velocity_rate, weight_power (inversion x + offset S t),
    Real.rpow_sub_one h₂, Cap.transport]
  have he : inversion z 2 = (radius z ^ 2)⁻¹ * z 2 := rfl
  rw [he]
  simp only [div_eq_mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
