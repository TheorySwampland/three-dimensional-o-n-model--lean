module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Definition

/-!
# Magnetic polynomials tested by a tangential mirror

A fixed integer bounds the number of monomials, their degrees, their
coefficients and the individual weights after normalization. The testing
cube has radius three times the initial radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


def scale (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) : ℝ :=
  Real.sqrt ((r:ℝ)^3 * boxSum ν (2*r))

def Word (ν : ProbabilityMeasure (SpinConfiguration 2)) (n r : ℕ) (X : Observable) : Prop :=
  ∃ m : ℕ, m ≤ n ∧ ∃ i : Fin m → Fin 2, ∃ w : Fin m → Site → ℝ,
    (∀ j, ∀ x ∈ box (3*r), |w j x| ≤ (n:ℝ)/scale ν (3*r)) ∧
    X = ∏ j, Signal.field (box (3*r)) (w j) (i j)

def polynomial (ν : ProbabilityMeasure (SpinConfiguration 2)) : Report.Family :=
  fun n r => { Y | ∃ m : ℕ, m ≤ n ∧ ∃ a : Fin m → ℝ, ∃ X : Fin m → Observable,
    (∀ j, |a j| ≤ (n:ℝ)) ∧ (∀ j, Word ν n r (X j)) ∧ Y = ∑ j, a j • X j }

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
