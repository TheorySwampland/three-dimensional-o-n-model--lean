module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-! A local energy estimate on a fixed logarithmic mesh. Both endpoints
are bounded in terms of the cost at the initial point of the step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter
open scoped Topology

/-- The estimate is imposed separately at each point in the chart. -/
def Control (w ε H : ℕ → ℝ) (c C δ : ℝ) (i : ℕ) : Prop :=
  c * w i ≤ H (i+1) - H i + C * ε i ^ δ ∧
  |H i| ≤ C * w i ^ δ ∧ |H (i+1)| ≤ C * w i ^ δ

/-- Each segment starting far out and staying in the chart before its
last point has small total cost. There is no restriction on that point. -/
def Short (w : ℕ → ℝ) (good : ℕ → Prop) : Prop :=
  ∀ a b : ℕ → ℕ, Tendsto a atTop atTop →
    (∀ᶠ n in atTop, a n < b n) →
    (∀ᶠ n in atTop, ∀ i ∈ Finset.Ico (a n) (b n), good i) →
    Tendsto (fun n => ∑ i ∈ Finset.Ico (a n) (b n), w i) atTop (𝓝 0)

/-- A quadratic gain is required only when the cost dominates the
background error. The size estimate holds in both regimes. -/
def Gain (w ε U : ℕ → ℝ) (a A δ : ℝ) (i : ℕ) : Prop :=
  (2 * ε i ≤ w i → a * w i ^ 2 ≤ U (i+1) - U i) ∧
  |U i| ≤ A * w i ^ (1 + δ) ∧ |U (i+1)| ≤ A * w i ^ (1 + δ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
