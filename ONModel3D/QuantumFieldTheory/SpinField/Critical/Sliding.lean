module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReverseFejer
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CellProfile

/-! The scale comparison for a common reflected spin law, with the
same profile that gives signed-window nondegeneracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Uniform comparison of susceptibility divided by the squared radius. -/
theorem sliding_of_reflection (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    susceptibility ν m / (m:ℝ)^2 ≤ slidingConstant * (susceptibility ν n / (n:ℝ)^2) := by
  obtain ⟨ρ,hρ,_⟩ := exists_unique_spin_spectral_measure (ν := ν) hr.stationary
  obtain ⟨A,ha⟩ := hρ.axialProfile hr hs
  exact ha.sliding (hρ.spinSpectrum hr hs) (Eventually.of_forall (cellDensity_support ρ))
    hg hn hnm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
