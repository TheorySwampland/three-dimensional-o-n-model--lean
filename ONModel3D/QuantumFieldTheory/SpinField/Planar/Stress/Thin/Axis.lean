module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Spread
public import MaximalCorrelation.Axis

/-! # The axial displacement criterion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- It suffices to obtain little-o along one fixed coordinate axis. -/
def SmallAxis (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ Q : ℕ, 4 ≤ Q ∧ ∀ s q : ℕ, 1 ≤ s → Q ≤ q →
    D ν s (Pi.single 0 (q:ℤ)) ≤ a / q

theorem ZeroMass.smallAxis (hm : ZeroMass ν (H ν))
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) : SmallAxis ν := by
  intro a ha
  obtain ⟨Q,hQ,hu⟩ := hm.pointwise hν ht a ha
  refine ⟨Q,hQ,fun s q hs hq => hu s q hs hq _ ?_⟩
  simp [Pi.norm_single]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
