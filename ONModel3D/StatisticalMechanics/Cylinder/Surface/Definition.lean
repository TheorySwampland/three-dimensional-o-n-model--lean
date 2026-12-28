module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Compare

/-! Compare periodic field windows with a zero-field Gibbs law at arbitrarily small cost per site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Surface

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β h κ : ℝ} {π : ProbabilityMeasure (SpinConfiguration N)}
  {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {R : ℕ}

def Transfer (β : ℝ) (π : ProbabilityMeasure (SpinConfiguration N)) (κ : ℝ) : Prop :=
  ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ {T : Type} [AddCommGroup T] [Fintype T] (p : Site →+ T),
    Set.InjOn p (box (R+2) : Set Site) → ∀ {h : ℝ}, 0 ≤ h → h ≤ κ/1000 →
      ∀ F : SpinConfiguration N → ℝ, Continuous F → (∀ σ, 0 ≤ F σ) →
        (∀ σ τ, (∀ x ∈ box R, σ x = τ x) → F σ = F τ) →
          (∫ σ, F (extendPeriod p σ) ∂Ghost.law N β p h) ≤
            Real.exp (κ*(R:ℝ)^3) * ∫ σ, F σ ∂π.toMeasure

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Surface
end
