module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition

/-! The two small cubes in large-charge/chargecriterion.md (4).
The same integer controls the inverse volume fractions, the distance from
the plane and both upper estimates. The first cube lies on the negative side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory

structure Separated (ν : ProbabilityMeasure (SpinConfiguration 2)) (M R : ℕ)
    (D E : Finset Site) : Prop where
  cubes : ∃ (a : Site) (r : ℕ),
    D = (box r).image (fun z => -a + z) ∧ E = (box r).image (fun z => a + z)
  left : D ⊆ box R
  right : E ⊆ box R
  card_left : (box R).card ≤ M * D.card
  card_right : (box R).card ≤ M * E.card
  far_left : ∀ x ∈ D, (R : ℤ) ≤ M * (-x 0)
  far_right : ∀ y ∈ E, (R : ℤ) ≤ M * y 0
  diam_left : ∀ x ∈ D, ∀ x' ∈ D, x - x' ∈ box R ∧ ∀ i, |x i - x' i| < -x 0
  diam_right : ∀ y ∈ E, ∀ y' ∈ E, y - y' ∈ box R ∧ ∀ i, |y i - y' i| < y 0
  lower : ∀ x ∈ D, ∀ y ∈ E, mass ν R / (box R).card / 2 ≤ kernel ν (x - y)
  upper : ∀ x ∈ D, ∀ y ∈ E, kernel ν (x - y) ≤ M * (mass ν R / (box R).card)
  magnetic : ∀ x ∈ D, ∀ y ∈ E, twoPoint ν (x - y) ≤ M * (boxSum ν R / (box R).card)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
