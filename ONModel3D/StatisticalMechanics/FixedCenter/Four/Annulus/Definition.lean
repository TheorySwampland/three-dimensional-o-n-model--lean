module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Small-radius passage estimates in response/passage-angle.md (3), (5).
The comparison shifts the squared radius by a number in a fixed window.
No independence or regularity of the conditional measure is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus

open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

def Compare (μ : Measure X) (r F G : X → ℝ) (h A : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → y ≤ h^2 → ∀ δ : ℝ, 65536*h^2 ≤ δ → δ ≤ 65537*h^2 →
    (∫ x in {x | r x ^ 2 ≤ y}, F x ∂μ) ≤
      A * ∫ x in {x | δ ≤ r x ^ 2 ∧ r x ^ 2 ≤ δ + y}, G x ∂μ

structure Input (μ : Measure X) (r F G : X → ℝ) (h A : ℝ) : Prop where
  pos : 0 < h
  nonneg : 0 ≤ A
  measurable : Measurable r
  radius : ∀ᵐ x ∂μ, 0 ≤ r x
  first : Integrable F μ
  second : Integrable G μ
  left : ∀ᵐ x ∂μ, 0 ≤ F x
  right : ∀ᵐ x ∂μ, 0 ≤ G x
  shift : Compare μ r F G h A

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus
end
