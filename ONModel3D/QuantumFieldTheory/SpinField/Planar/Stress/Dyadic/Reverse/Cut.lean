module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Edge

/-!
# A single short edge strip in a partly opened surface

The strip lies in a small box around a point on the outer wall.
A second covering keeps track of its length in units of strip width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stiffness.Frozen (crossing)
open WallGate

/-- The normalized expectation after deleting the listed bonds. -/
def cut (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond)
    (f : Observable) := ∫ σ, f σ * Door.factor ν D σ ∂ν.toMeasure

/-- Geometry of one short piece of the omitted edge strips. -/
def Patch (k g m : ℕ) (K : Finset LatticeBond) : Prop :=
  ∃ (z : Site) (U Z : Finset Site), ‖z‖ = 4 * (k : ℝ) ∧
    (∀ e ∈ K, e.1 ∈ U ∧ target e ∈ U) ∧
    (∀ x ∈ U, 128 * ‖x - z‖ ≤ (g : ℝ)) ∧
    Z.card * m ≤ 8 * g ∧ (∀ x ∈ U, ∃ y ∈ Z, ‖x - y‖ ≤ 10 * (m : ℝ))

def PieceBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (β C : ℝ) (J : ℕ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ f, Test r f →
    ∀ k : ℕ, r ≤ 2 * k → k ≤ r →
    ∀ g m : ℕ, 8 * g ≤ r → J ≤ m → J * m ≤ g →
    ∀ D K : Finset LatticeBond, D ⊆ crossing (box (4 * k)) →
      K ⊆ crossing (box (4 * k)) → Disjoint D K → Patch k g m K →
        cut ν (D ∪ K) f ≤ cut ν D f +
          C * ((m : ℝ) / g) ^ β * average (k - g) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
