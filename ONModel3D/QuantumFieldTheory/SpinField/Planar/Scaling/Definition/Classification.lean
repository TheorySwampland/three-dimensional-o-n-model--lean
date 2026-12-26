module

public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Scaling

/-! A change of units and its effect on every joint reconstruction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology

variable {N : ℕ+}

namespace Interaction

/-- Replace the common field unit z by another deterministic positive
unit w along the same mesh. The mesh need not be monotone. -/
def changedLaw (ν : ProbabilityMeasure (SpinConfiguration N))
    (z : Spacing → Spacing) (F : Spacing → SpinConfiguration N → Field N)
    (a : ℕ → Spacing) (w : Spacing → Spacing) (j : ℕ) : FieldLaw N :=
  ν.map fun σ => ((w (a j)).val / (z (a j)).val) • F (a j) σ

/-- A nonzero weak limit alone determines the limiting unit ratio. Every
joint reconstruction uses that same multiplier in every component and order. -/
def ClassifiesNonzeroLimits (ν : ProbabilityMeasure (SpinConfiguration N))
    (z : Spacing → Spacing) (F : Spacing → SpinConfiguration N → Field N)
    (μ : FieldLaw N) (W : JointDistribution 2 (Fin N)) : Prop :=
  ∀ (a : ℕ → Spacing) (w : Spacing → Spacing) (η : FieldLaw N), Vanishing a →
    Tendsto (changedLaw ν z F a w) atTop (𝓝 η) →
    η.toMeasure ≠ Measure.dirac (0 : Field N) →
    ∃ c : Spacing,
      Tendsto (fun j => (w (a j)).val / (z (a j)).val) atTop (𝓝 c.val) ∧
      (∀ b : Spacing, η = μ.map (fun ω => b.val • ω) ↔ b = c) ∧
      (∃ T V, Reconstructs η T V) ∧
      ∀ T V, Reconstructs η T V →
        ∀ n l f, V n l f = (c.val : ℂ) ^ n * W n l f

end Interaction
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
