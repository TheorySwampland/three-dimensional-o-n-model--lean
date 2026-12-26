module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Scale
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Chance

/-! An error bound at every admissible block radius. Only the
scalar costs have to be bounded measurable random variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Filter PhaseDiagram Moderate
open Finset
open scoped Topology

abbrev Outcome (T : Type) (N : ℕ+) := (T → Bool) → (Vertex T → Spin N) → ℝ

variable {N : ℕ+} {k : ℕ}

def Budget (K : Matrix (DyadicTorus k) (DyadicTorus k) ℝ) (L : ℝ) (R : ℕ) (w : ℝ) : Prop :=
  ∃ e : ℝ, Spectral.Bound (Spectral.high R K) (L * R^2) e ∧
    lowTail K (Spectral.difference R) (L / R) ≤ w - e

def Input (p L : ℝ) (H : (Vertex (DyadicTorus k) → Spin N) → ℝ)
    (K : (DyadicTorus k → Bool) → (Vertex (DyadicTorus k) → Spin N) →
      Matrix (DyadicTorus k) (DyadicTorus k) ℝ) : Prop :=
  ∀ R : ℕ, 0 < R → p * R^2 ≤ 1 → ∃ w : Outcome (DyadicTorus k) N,
    (∀ ω, Variance.Tame (w ω)) ∧ Variance.chance p H w ≤ L * p * R * Fintype.card (DyadicTorus k) ∧
    ∀ ω σ, Budget (K ω σ) L R (w ω σ)

/-- Scale separation and number of dyadic levels required by the estimates. -/
structure Suitable (p L M : ℝ) : Prop where
  pos : 0 < p
  small : p ≤ 1
  slack : 1024 ≤ L
  field : 0 < M
  unit : M ≤ 1
  room : 4 * L^5 / M^2 ≤ 1 / √p
  levels : ∀ j : ℕ, (2 : ℝ)^j ≤ 1 / √p → (j : ℝ) + 1 ≤ L

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
