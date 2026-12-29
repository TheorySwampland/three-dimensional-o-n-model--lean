module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Edge

/-! One short edge strip in a partly opened surface, with constants common
to all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stiffness.Frozen (crossing)
open WallGate

variable {β : ℝ}

/-- The normalized expectation after deleting the listed bonds. -/
def cut (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond)
    (f : Observable) := ∫ σ, f σ * Door.factor β ν D σ ∂ν.toMeasure

def PieceBound (ζ C : ℝ) (J : ℕ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
    ∀ f, Test r f →
    ∀ k : ℕ, r ≤ 2 * k → k ≤ r →
    ∀ g m : ℕ, 8 * g ≤ r → J ≤ m → J * m ≤ g →
    ∀ D K : Finset LatticeBond, D ⊆ crossing (box (4 * k)) →
      K ⊆ crossing (box (4 * k)) → Disjoint D K → Patch k g m K →
        cut β ν (D ∪ K) f ≤ cut β ν D f +
          C * ((m : ℝ) / g) ^ ζ * average β (k - g) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
end
