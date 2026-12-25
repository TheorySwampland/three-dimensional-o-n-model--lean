module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Definition

/-! The statement on two far legs for the module `Backward`, arrival/ratio.md and
arrival/square.md (2), in the range in which it is used there: the second charges of the
two scales are almost equal. The outer windows are the bounded windows of a shell, without
smoothness, and both far legs read the same window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open MeasureTheory
open Duration (windowed)
open Ratio (relative)
open Combine (IsShell)
open Chain (sample)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {N : ℕ+}

/-- Two far legs from one outer window meet two inner windows as if they were
independent, when the second charge has hardly changed between the two scales. The inner
windows have the weights `φ (x / R) / R ^ 3`, and the outer one has the response one. -/
def TwoLeg (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (a b C : ℝ), 0 < a → ∀ (L : ℕ) (φ ψ : Space → ℝ), Continuous φ → Continuous ψ →
    tsupport φ ⊆ Metric.ball 0 L → tsupport ψ ⊆ Metric.ball 0 L → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∃ M m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + M,
        |relative i j ν n / relative i j ν m - 1| ≤ δ → ∀ h, IsShell i j ν a b C (2 ^ n) h →
          |windowed i j ν {sample (2 ^ m) L φ, sample (2 ^ m) L ψ} {h, h} / 2 -
            (∫ x, φ x) * ∫ x, ψ x| ≤ ε

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
