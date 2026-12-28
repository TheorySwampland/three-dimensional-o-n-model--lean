module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Average

/-! The first moment can contain an exponential gain. Interpolation
uses the physical Taylor radius in the truncation threshold, retaining
one full copy of that radius in the ordinary norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain

variable {I J A : Type} [Fintype I] [Fintype J] [MeasurableSpace A]
    {μ : FieldLaw 2} {P : Measure A} [IsProbabilityMeasure P]
    {T : A → Table I} {U : A → Table J} {x : Point 2} {r s c B L M H K : ℝ}
    {w : A → Weight I} {v : A → Weight J}

private theorem separate {u A B E z : ℝ} (hu : 0 < u) (t D : ℝ)
    (he : ∀ R : ℝ, 0 < R → z^2 ≤ t^2 *
      (R * (E*u*Real.exp (-3*D)) + R⁻¹^2 * (8*(A*u^4+B*u^4)))) :
    z ≤ |t| * u * Real.exp (-D) * Real.sqrt (E + 8*(A+B)) := by
  have hz := he (u * Real.exp D) (by positivity)
  have h₁ : Real.exp D * Real.exp (-3*D) = Real.exp (-D)^2 := by
    rw [← Real.exp_add,sq,← Real.exp_add]
    congr 1
    ring
  apply le_of_sq_le_sq _ (by positivity)
  refine hz.trans ?_
  calc
    _ = t^2 * u^2 * Real.exp (-D)^2 * (E + 8*(A+B)) := by
      rw [mul_inv,← Real.exp_neg,show u * Real.exp D * (E*u*Real.exp (-3*D)) =
        u^2 * E * (Real.exp D * Real.exp (-3*D)) by ring,h₁]
      field_simp
    _ ≤ _ := by
      rw [mul_pow,mul_pow,mul_pow,sq_abs]
      rw [Real.sq_sqrt']
      exact mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)

theorem transfer (hm : RegularLaw μ) {C D E u : ℝ}
    (hT : ValidPlan μ T x r c B M K w) (hU : ValidPlan μ U x s c B L H v)
    (hx : ∀ a, Fourth μ.toMeasure ((T a).rootRead μ M (w a)) (C*u^4))
    (hy : ∀ a, Fourth μ.toMeasure ((U a).rootRead μ L (v a)) (D*u^4))
    (hu : 0 < u) (t q : ℝ)
    (he : (∫ a, ∫ ω, |(T a).rootRead μ M (w a) ω - (U a).rootRead μ L (v a) ω|
      ∂μ.toMeasure ∂P) ≤ E*u*Real.exp (-3*q)) :
    ‖plan μ P T M t w - plan μ P U L t v‖ ≤
      |t| * u * Real.exp (-q) * Real.sqrt (E + 8*(C+D)) :=
  separate hu t q fun _ hR => plan_square hm hT hU hx hy he hR t

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
