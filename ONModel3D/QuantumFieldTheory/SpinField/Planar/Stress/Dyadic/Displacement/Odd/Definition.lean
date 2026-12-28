module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Definition

/-!
# The bounded odd-channel mirror estimate
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter

/-- The uniform bound is measured before averaging any translates.
The observation radius may be restricted to sufficiently large boxes. -/
def OddBounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (ε C : ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ r : ℕ in atTop, ∀ X : Observable, InBox ν r X → Invariant X →
    (∀ σ, X (σ ∘ Neg.neg) = -X σ) →
    ∀ M : ℝ, 0 ≤ M → (∀ σ, |X σ| ≤ M) →
    ∀ s : ℕ, k*r ≤ s → mirror ν X s ≤ C * ((r : ℝ)/s) ^ (2+ε) * M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
