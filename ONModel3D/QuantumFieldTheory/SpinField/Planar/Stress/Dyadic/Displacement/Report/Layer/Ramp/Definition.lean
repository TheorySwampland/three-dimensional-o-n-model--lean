module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Definition
public import ONModel3D.StatisticalMechanics.Translation

/-!
# Conditional true-spin information with a rectangular record

Only the case without a noisy report is used. The tested sets
can be arbitrary subsets of the inner and outer regions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology


/-- Axial integer rectangle, including both endpoints. -/
def rect (e : Site × Site) : Finset Site :=
  Fintype.piFinset fun j => Finset.Icc (e.1 j) (e.2 j)

/-- Conditional mutual information of the finite true-spin sets P
and Q when the spins on J are known. -/
def cmi (ν : ProbabilityMeasure (SpinConfiguration 2)) (J P Q : Finset Site) : ℝ :=
  marginalEntropy ν (J ∪ P) + marginalEntropy ν (J ∪ Q) -
    marginalEntropy ν ((J ∪ P) ∪ Q) - marginalEntropy ν J

/-- Fixed-ratio true-spin bound with a bounded number of rectangular records. -/
def Ramp (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ m : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℕ in atTop, ∀ (c : Site) (K : Finset (Site × Site)),
    K.card ≤ m → ∀ P Q : Finset Site, P ⊆ move c (box r) →
    Disjoint Q (move c (box (2*r))) →
    Disjoint P (K.biUnion rect) → Disjoint Q (K.biUnion rect) →
    cmi ν (K.biUnion rect) P Q ≤ A

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
