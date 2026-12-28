module

public import QFTInfra.Foundation.Spacetime
public import Mathlib.Analysis.Real.Sqrt

/-!
# Euclidean configurations
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Foundation

/-- Coincident configurations, including every pair of distinct labels. -/
def coincidenceLocus (d n : ℕ) : Set (Config d n) :=
  {x | ∃ i j : Fin n, i ≠ j ∧ x i = x j}

/-- Euclidean length, independently of the norm on the coordinate function space. -/
def radius {d : ℕ} (x : Point d) : ℝ := Real.sqrt (∑ i, x i ^ 2)

end QFTInfra.Foundation
end
