module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Definition

/-! Fourth moments for the projected derivative of a smoothed spin square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block

open MeasureTheory

variable {Ω T : Type} [MeasurableSpace Ω] [AddCommGroup T] [Fintype T]

/-- The gain over the general block bound comes from cancellation of
the complete rotations within the averaging cube of side `n`. -/
def Fourth (μ : Measure Ω) (p : Site →+ T) (L n : ℕ) (m f : Ω → T → ℝ) (C : ℝ) : Prop :=
  (∀ i, (∫ σ, f σ i ^ 4 ∂μ) ≤ C) ∧
  (∀ k : ℕ, 0 < k → k ≤ L → ∀ i : T,
    (∫ σ, (∑ x ∈ Typical.cube k, m σ (i + p x) * f σ (i + p x)) ^ 4 ∂μ) ≤
      C * k^8 * n^2) ∧
  (∫ σ, (∑ i, m σ i * f σ i) ^ 4 ∂μ) ≤ C * Fintype.card T ^ 2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block
end
