module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Recovery

/-!
# Finite smooth approximations in the reflected cube

The list of test functions is fixed before choosing the spacing, the
support, the signed site weights or the magnetic component.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.Foundation

def Net (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) : Prop :=
  ∀ C d : ℝ, 0 < C → 0 < d → ∃ I : Finset (SpinTest 2), (∀ f ∈ I, Inside f) ∧
    ∀ᶠ a : Spacing in atBot, ∀ V : Finset Site, (↑V : Set Site) ⊆ location a ⁻¹' cube →
      ∀ w : Site → ℝ, (∀ x ∈ V, |w x| ≤ C * a.val ^ 3 * (z a).val) →
        ∀ k : Fin 2, ∃ f ∈ I,
          (∫ σ, |(∑ x ∈ V, w x * (σ x).val k) - ((z a).val • S a σ) f| ∂ν.toMeasure) ≤ d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth
end
