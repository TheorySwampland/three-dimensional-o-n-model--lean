module

public import Mathlib.MeasureTheory.Measure.Real

/-! Two one-dimensional estimates for the total squared radius in four axes.
The upper bound near zero controls inverse moments. The lower bound controls
the size of a polynomial by its weighted mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory Set

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]

/-- A unit-interval reading with quadratic mass near zero and a polynomial
lower bound on neighborhoods, staying away from zero by a fixed fraction
of the neighborhood size. -/
structure Radius (μ : Measure Ω) (X : Ω → ℝ) (m : ℕ) (C : ℝ) : Prop where
  cont : Continuous X
  mem : ∀ x, X x ∈ Icc 0 1
  pos : ∀ᵐ x ∂μ, 0 < X x
  upper : ∀ t : ℝ, 0 < t → μ.real {x | X x ≤ t} ≤ C * t ^ 2
  lower : ∀ u ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → r ≤ 1 →
    (r / 128) ^ m ≤ μ.real {x | r / 8 ≤ X x ∧ |X x - u| ≤ r}

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
