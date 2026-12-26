module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Separation.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Period
import Mathlib.Tactic

/-! The small-magnetization input for the zero-field prism. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration

open MeasureTheory Finset
open scoped InnerProductSpace

open Filter PhaseDiagram

def Bulk (N : ℕ+) (β : ℝ) (r : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ b : ℝ, 0 < b ∧ ∃ m : ℝ, 0 < m ∧
    ∀ᶠ L in Shape.widths, ∀ (n : ℕ) [NeZero n], n = r * L.val →
      (Cylinder.Periodic.law N L β n).real {σ | ‖torusMean σ‖ < m} ≤ A * Real.exp (-b * L.val)


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration
end
