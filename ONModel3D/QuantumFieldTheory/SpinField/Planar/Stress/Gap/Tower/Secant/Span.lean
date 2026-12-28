module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Map

/-! # A generating family closed under physical secants -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower

open Critical MeasureTheory QFTInfra.Foundation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}

/-- Closure is imposed on generators, allowing each of their secants
to have its own mesoscopic length. -/
def ClosedSecant (P : System ν z n E) : Prop :=
  ∃ (κ : Type) (g : κ → E), Submodule.span ℝ (Set.range g) = ⊤ ∧
    ∀ i j, ∃ y, Secant.Represents (P.source (g j)) (P.source y) i

theorem ClosedSecant.complete (h : ClosedSecant P) (R : Readings P) : R.Complete := by
  obtain ⟨_, g, hg, hs⟩ := h
  exact R.complete_of_span g hg hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower
end
