module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall

/-!
# Two mirror estimates for internally invariant readings

The odd channel uses the sixth moment in a small free box. For a
centered reading the normalization is the free absolute prediction on
the wall of the initial box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

/-- An internally invariant scalar observable. -/
def Invariant (X : Observable) : Prop :=
  ∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2, ∀ σ τ : SpinConfiguration 2,
    (∀ x, (τ x).val = O (σ x).val) → X τ = X σ

def OddGain (ν : ProbabilityMeasure (SpinConfiguration 2)) (ε C : ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ r : ℕ in atTop, ∀ X : Observable, InBox ν r X → Invariant X →
    (∀ σ, X (σ ∘ Neg.neg) = -X σ) → MemLp X 6 (freeCube (2*r)).toMeasure →
    ∀ s : ℕ, k*r ≤ s → mirror ν X s ≤ C * ((r : ℝ)/s) ^ (2+ε) *
      (eLpNorm X 6 (freeCube (2*r)).toMeasure).toReal

def EvenGain (ν : ProbabilityMeasure (SpinConfiguration 2)) (ε C : ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ r : ℕ in atTop, ∀ X : Observable, InBox ν r X → Invariant X →
    (∫ σ, X σ ∂ν.toMeasure) = 0 →
    ∀ s : ℕ, k*r ≤ s → mirror ν X s ≤ C * ((r : ℝ)/s) ^ (1+ε) * prediction X r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
