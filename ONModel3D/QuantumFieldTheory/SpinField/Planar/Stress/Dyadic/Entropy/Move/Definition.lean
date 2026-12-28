module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move.Interpolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Motion

/-! # Bounded families of separated flat bond sets -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState shift translate)
open scoped Topology

namespace Move

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open WallGate

/-- The number of coordinate planes and the box multiplier are independent
of the two lengths `n` and `m`. -/
structure Pack {K : Type} (L J n m : ℕ) (D : K → Finset LatticeBond)
    (A : K → Finset Site) : Prop where
  endpoints : ∀ k, ∀ e ∈ D k, e.1 ∈ A k ∧ target e ∈ A k
  inside : ∀ k, A k ⊆ box (L*n)
  flat : ∀ k, Door.Flat J (A k)
  apart : Pairwise fun i j => ∀ x ∈ A i, ∀ y ∈ A j, (m : ℝ) ≤ ‖x-y‖

def word {K : Type} [Fintype K] (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D : K → Finset LatticeBond) : Observable :=
  fun σ => ∏ k, Door.factor ν (D k) σ

/-- Unit for the four successive displacement ranges. -/
def stride (L : ℕ) : ℕ := 256 * (L+1)

/-- A common radius for all translations, in units of the observation scale. -/
def travel (L : ℕ) : ℕ := 20 * stride L

end Move

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
