module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ShearTurn
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ShearRotation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ShearDerivative

/-! The finite same-site four-point bound of os/vector/shear.md, lines 23–33.
The two pairs rotate through a common angle perpendicular to the field.
The sign of the angle compensates for the generator convention. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory
open Critical.Charge (Residual)
open Critical.Activation (fieldLaw continuous_component)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {β : ℝ}

theorem isShearInvariant_fieldLaw {u p q : Fin N} (β : ℝ) (π : Site →+ T) (H : ℝ)
    (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q) (a b : T) :
    IsShearInvariant (fieldLaw β π u H) (fun η => (η a).val p) (fun η => (η a).val q)
      (fun η => (η b).val p) (fun η => (η b).val q) := by
  intro t F _
  have he := integral_fieldLaw_planeTurn β π H hup huq (-t)
    (fun η => F ((η a).val p) ((η a).val q) ((η b).val p) ((η b).val q))
  simpa only [planeTurn_first hpq, planeTurn_second hpq, Real.cos_neg, Real.sin_neg,
    neg_mul, sub_eq_add_neg, neg_neg, add_comm] using he

theorem shear_fieldLaw_le {i j : Fin N} {u v : Residual i j} (hij : i ≠ j)
    (hβ : 0 ≤ β) (π : Site →+ T) (H : ℝ) (huv : u ≠ v) (a b : T) :
    let μ := fieldLaw β π u.val H
    (∫ η, (η a).val v.val * (η a).val i * (η b).val v.val * (η b).val i ∂μ.toMeasure) ≤
      (∫ η, (η a).val v.val * (η b).val v.val ∂μ.toMeasure)^2 := by
  have hu : u.val ≠ v.val := fun he => huv (Subtype.ext he)
  have hi := isShearInvariant_fieldLaw β π H hu u.property.1 v.property.1 a b
  have hid := hi.identity (continuous_component _ _) (continuous_component _ _)
    (continuous_component _ _) (continuous_component _ _)
  have hd := integral_shear_le (fieldLaw β π u.val H)
    (continuous_component v.val a) (continuous_component v.val b) (continuous_component i a)
    hi.integral_first hi.integral_squares_sub hi.integral_squares_sub_mul
    (variance_shear_tilt_le hij hβ π H huv a b)
  exact (mul_le_mul_iff_right₀ zero_lt_two).mp (hid.symm.trans_le hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
