module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Tangent
import Mathlib.Tactic.Ring

/-! Differentiate the formal inverse and square root on units. The reference contributes exactly half its logarithmic derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density

open Finset PowerSeries WordJet Arm
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p q : X → Direction} {ι : Type} {s : Finset ι} {f : ι → X → Direction}

theorem tangent_inv (hp : Graded p) (hz : ∀ z, constantCoeff (p z) ≠ 0) (x y : X) :
    tangent (fun z => (p z)⁻¹) x y = -((p x)⁻¹ * tangent p x y * (p x)⁻¹) := by
  have he : (fun z => p z * (p z)⁻¹) = fun _ => 1 :=
    funext fun z => PowerSeries.mul_inv_cancel _ (hz z)
  have ht := tangent_mul hp hp.inv x y
  rw [he,tangent_const] at ht
  have h := congrArg ((p x)⁻¹ * ·) ht
  rw [mul_zero,mul_add,← mul_assoc _ (p x),PowerSeries.inv_mul_cancel _ (hz x),one_mul,
    ← mul_assoc] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.symm)

theorem tangent_root (hp : Graded p) (hz : ∀ z, coeff 0 (p z) = 1) (x y : X) :
    tangent (fun z => referenceRoot (p z)) x y =
      referenceRoot (p x) * (C (1/2 : ℝ) * ((p x)⁻¹ * tangent p x y)) := by
  let r (z) := referenceRoot (p z)
  have he : (fun z => r z * r z) = p := funext fun z => referenceRoot_square (hz z)
  have ht := tangent_mul (hp.root hz) (hp.root hz) x y
  change tangent (fun z => r z * r z) x y = tangent r x y * r x + r x * tangent r x y at ht
  rw [he] at ht
  have h₀ : constantCoeff (p x) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,hz]
    exact one_ne_zero
  have h₁ : C (1/2 : ℝ) + C (1/2 : ℝ) = 1 := by rw [← map_add,add_halves,map_one]
  change tangent r x y = r x * (C (1/2 : ℝ) * ((p x)⁻¹ * tangent p x y))
  rw [ht]
  calc
    _ = (C (1/2 : ℝ) + C (1/2 : ℝ)) * ((p x)⁻¹ * (r x * r x)) * tangent r x y := by
      rw [h₁,show r x * r x = p x from congrFun he x,PowerSeries.inv_mul_cancel _ h₀,one_mul,one_mul]
    _ = _ := by ring

theorem tangent_unit (hp : Graded p) (x y : X) :
    tangent (Profile.unitSeries p) x y = C (Profile.base p)⁻¹ * tangent p x y := by
  by_cases h : Profile.base p = 0
  · have he : Profile.unitSeries p = fun _ => 1 := by
      funext z
      rw [Profile.unitSeries,ite_eq_left h]
    rw [he,tangent_const,h,inv_zero,map_zero,zero_mul]
  have he : Profile.unitSeries p = fun z => C (Profile.base p)⁻¹ * p z := by
    funext z
    rw [Profile.unitSeries,ite_eq_right h]
  rw [he,tangent_mul (Graded.constant _) hp,tangent_const,zero_mul,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density
end
