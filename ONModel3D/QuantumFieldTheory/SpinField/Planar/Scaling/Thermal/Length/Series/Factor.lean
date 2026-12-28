module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Absolute

/-! A product of independent XY systems. The complex insertion factors
before integration. At zero field the two factors are real by conjugation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Series

open MeasureTheory StatisticalMechanics PhaseDiagram XY FixedCenter.Four

variable {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E]
  {π : ((I → Circle) × (J → Circle)) → (K → Circle)}
  {q : E → Charge K} {q₁ : E → Charge I} {q₂ : E → Charge J}
  {A A₁ A₂ : E → ℝ}
  (hπ : MeasurePreserving π ((product I).prod (product J)) (product K))
  (hw : ∀ z, angleWeight q A 1 (π z) =
    angleWeight q₁ A₁ 1 z.1 * angleWeight q₂ A₂ 1 z.2)

include hπ hw

private theorem coefficient_mul (p : Charge K) (p₁ : Charge I) (p₂ : Charge J)
    (hp : ∀ z, p (π z) = p₁ z.1 * p₂ z.2) :
    coefficient q A p = coefficient q₁ A₁ p₁ * coefficient q₂ A₂ p₂ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← Word.constant_one, ← Word.constant_one, ← Word.constant_one]
  unfold Word.constant
  rw [← hπ.map_eq, integral_map hπ.aemeasurable
    (by rw [hπ.map_eq]; exact (Word.integrable_constant q A 1 p).aestronglyMeasurable),
    ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [hp, hw, Circle.coe_mul, Complex.ofReal_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- The normalized character factors when both the Boltzmann weight and
the insertion factor in coordinates with product Haar measure. -/
theorem factor (p : Charge K) (p₁ : Charge I) (p₂ : Charge J)
    (hp : ∀ z, p (π z) = p₁ z.1 * p₂ z.2) :
    fourier q A p = fourier q₁ A₁ p₁ * fourier q₂ A₂ p₂ := by
  have hZ := coefficient_mul hπ hw 1 1 1 (fun _ => by simp)
  simp only [coefficient_one] at hZ
  rw [fourier, fourier, fourier, coefficient_mul hπ hw p p₁ p₂ hp, hZ, div_mul_div_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Series
