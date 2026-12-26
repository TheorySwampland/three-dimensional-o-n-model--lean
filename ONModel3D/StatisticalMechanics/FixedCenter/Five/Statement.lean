module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Statement

/-! The easy-plane pressure used for the five-plane recursion. The exponent is chosen before the rotation strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five

open Filter MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+}

def Q : ℝ := 567/25
def r : ℝ := 567/467

theorem r_eq : r = Q / (Q - 4) := by norm_num [r, Q]

/-- The bound on the log moment generating function of a centered, squared planar radius. -/
def PressureBound (β : ℝ) (a b : Fin N) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ k in atTop,
    Real.log (mean (Large.action β (dyadicProjection k)) (fun σ : DyadicTorus k → Spin N =>
      Real.exp (s * ∑ x, (Moderate.planar a b (σ x) - 2 / N)))) ≤
        C * s ^ r * Fintype.card (DyadicTorus k)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five
end
