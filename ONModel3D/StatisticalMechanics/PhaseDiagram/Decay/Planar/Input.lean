module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Record

/-! The arithmetic input of xy/endpoint.md (5). In base-two logarithms `x j` is
the box sum at radius `2 ^ j`, `D j` is the accumulated loss against quadratic
growth up to a bounded error, and `e j` is the normalized fourth cumulant.
Every step loses at most an arbitrarily small amount in the wrong direction,
and a step with a non-negligible cumulant gains a fixed amount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar

open Filter

structure IsLoss (x D e : ℕ → ℝ) : Prop where
  close : ∃ C : ℝ, ∀ n : ℕ, |D n - (2 * n - x n)| ≤ C
  drift : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, -ε ≤ D (j + 1) - D j
  gain : ∀ ζ : ℝ, 0 < ζ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, ζ ≤ e j → r ≤ D (j + 1) - D j

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar
end
