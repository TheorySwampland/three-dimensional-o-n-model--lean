module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Choice

/-! Uniform choice of a sufficiently fine mesh for the two finite
four-arm experiments. The mesh may be refined to retain other readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify

open Filter Critical.Interaction

/-- A single constant and first doubling apply to all limiting laws.
The four-arm probabilities themselves are measured before either limit. -/
def Cutoff (L : ℕ → Row) (P : FieldLaw 2) (G : ℝ → ℝ) (K : ℝ) (n : ℕ) : Prop :=
  ∀ Q ∈ cluster P G, ∀ Δ : ℝ, Scales Q Δ →
    ∀ S : ℕ → ℝ, Tendsto S atTop atTop → HasFieldLimit atTop (zoom P G ∘ S) Q →
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ a in atTop, good i a) ∧
      ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → Tendsto v atTop atTop →
        Rate (L ∘ v) S Δ K n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify
end
