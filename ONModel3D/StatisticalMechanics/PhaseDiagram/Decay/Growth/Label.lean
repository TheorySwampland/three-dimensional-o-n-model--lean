module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Row

/-! Means of tables of labels, large-charge/labelexchange.md. A label at `x` stands
for `z x` or its conjugate, and opposite labels at the same site are kept. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+}

/-- The product of the labels `z x`, `x ∈ P`, and `conj (z y)`, `y ∈ M`. -/
def labels (i j : Fin N) (P M : Multiset Site) (σ : SpinConfiguration N) : ℂ :=
  (P.map fun x => coord i j (σ x)).prod * (M.map fun y => starRingEnd ℂ (coord i j (σ y))).prod

/-- The mean of a table with positive labels `P` and negative labels `M`. -/
def table (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (P M : Multiset Site) : ℝ :=
  (∫ σ, labels i j P M σ ∂ν.toMeasure).re

/-- One double label at the origin against two ordinary ones, `H u v` of the notes. -/
def triple (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (x u v : Site) : ℝ :=
  table i j ν {x,x} {u,v}

/-- The smoothed amplitude `B r`, the largest `(l / r) ^ ρ * b l` with `l ≤ r`. -/
def envelope (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (ρ : ℝ) (r : ℕ) : ℝ :=
  ⨆ l : Finset.Icc 1 r, ((l.val : ℝ) / r) ^ ρ * double i j ν l.val

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
