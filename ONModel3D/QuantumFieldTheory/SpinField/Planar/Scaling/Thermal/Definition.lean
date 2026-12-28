module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Basic

/-! The same thermal unit governs the uniform perturbation and the
annular perturbation. The length variable is measured in lattice steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Filter
open scoped Topology

/-- Inverse temperature for a fixed dose. -/
def temperature (β : ℝ) (T : ℕ → ℝ) (n : ℕ) (q : ℝ) : ℝ := β - q / T n

/-- Inverse correlation length measured in the units of the test. -/
def rate (β : ℝ) (T : ℕ → ℝ) (m : ℝ → ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  (n : ℝ) * m (temperature β T n q)

/-- One unit of dose gives a uniform lower bound at every large integer. -/
def Positive (β : ℝ) (T : ℕ → ℝ) (m : ℝ → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ rate β T m n 1

/-- A common eventual bound, with the starting index allowed to depend on
the dose. The same realizing sequence is used throughout. -/
def Capped (β : ℝ) (T : ℕ → ℝ) (m : ℝ → ℝ) (u : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop, rate β T m (u i) q ≤ C

/-- A scale ratio is taken along the original sequence, for each fixed
integer magnification separately. -/
def Ratio (T : ℕ → ℝ) (u : ℕ → ℕ) (y : ℝ) : Prop :=
  ∀ a : ℕ, 1 < a → Tendsto (fun i => T (u i) / T (u i / a)) atTop (𝓝 ((a : ℝ) ^ y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
