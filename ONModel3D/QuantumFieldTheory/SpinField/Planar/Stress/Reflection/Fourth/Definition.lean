module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior

/-!
# Outer deletion on an already punctured lattice

The inner cut encloses the radius-`4t` cube. Tests of the middle wall
are kept at radius `64t` while the outer volume grows without bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

def punctured (t n : ℕ) : ProbabilityMeasure (SpinConfiguration 2) :=
  volumeLaw betaChi (box n \ box (4 * t)) 0 (exterior 0)

def ArmEstimate (a : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 64 * (64 * t) ≤ L →
    ∀ᶠ n : ℕ in atTop, WallLoss (punctured t n) (punctured t (4 * L)) (64 * t) D
      (D * ((t : ℝ) / L) ^ a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
