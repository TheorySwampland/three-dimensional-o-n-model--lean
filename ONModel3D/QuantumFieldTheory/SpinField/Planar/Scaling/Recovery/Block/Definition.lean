module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition

/-! # Magnetic records in a region

The observation set may vary along the sequence of meshes. Each
compactly supported test must be available eventually. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block

open Critical Scaling MeasureTheory Filter QFTInfra.Foundation

def Inside (D : Set (Point 2)) (f : SpinTest 2) : Prop :=
  HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ D

def Generates (D : Set (Point 2)) (μ : FieldLaw 2) (b : ℕ → Cut) : Prop :=
  (∀ i, Inside D (b i).test ∧
    μ.toMeasure {ω | ω (b i).test = (b i).level} = 0) ∧
  ∀ f, Inside D f → ∃ g : (ℕ → Bool) → ℝ, Measurable g ∧
    ∀ᵐ ω ∂μ.toMeasure, g (bits b ω) = ω f

def Contains (D : Set (Point 2)) (a : ℕ → Spacing) (A : ℕ → Set Site) : Prop :=
  ∀ f, Inside D f → ∀ᶠ i : ℕ in atTop, location (a i) ⁻¹' tsupport ⇑f ⊆ A i

/-- The same finite list handles every signed set of weights on a
fixed compact subset of the observation region. -/
def Smooth.Net (D : Set (Point 2)) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (S : LatticeFamily) (z : Spacing → Spacing) : Prop :=
  ∀ U : Set (Point 2), IsCompact U → U ⊆ D → ∀ C d : ℝ, 0 < C → 0 < d →
    ∃ I : Finset (SpinTest 2), (∀ f ∈ I, Inside D f) ∧
      ∀ᶠ a : Spacing in atBot, ∀ V : Finset Site, (↑V : Set Site) ⊆ location a ⁻¹' U →
        ∀ w : Site → ℝ, (∀ x ∈ V, |w x| ≤ C * a.val ^ 3 * (z a).val) →
          ∀ k : Fin 2, ∃ f ∈ I,
            (∫ σ, |(∑ x ∈ V, w x * (σ x).val k) - ((z a).val • S a σ) f| ∂ν.toMeasure) ≤ d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block
end
