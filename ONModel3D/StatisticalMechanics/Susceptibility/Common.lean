module

public import ONModel3D.StatisticalMechanics.Susceptibility.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Result

/-! Identify the same divergence test and stationary correlation as in the periodic threshold theorem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility

namespace Common

open PhaseDiagram Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical (susceptibility)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem correlation_eq (ν : ProbabilityMeasure (SpinConfiguration N)) :
    correlation ν = spinTwoPoint ν := rfl

theorem boxSum_eq (ν : ProbabilityMeasure (SpinConfiguration N)) :
    boxSum ν = susceptibility ν := rfl

theorem divergence_iff (hN : 2 ≤ N.val) :
    β ∈ divergenceSet N ↔ β ∈ Threshold.unbounded N := by
  constructor
  · rintro ⟨hb,μ,ht,hg,hs⟩
    exact (Threshold.unbounded_iff_stationary hN hb ht hg).mpr hs
  intro h
  obtain ⟨ht,hg,_⟩ := isotropicState_spec N β
  exact ⟨h.1,_,ht,hg,(Threshold.unbounded_iff hN |>.mp h).2⟩

theorem boundary (hN : 2 ≤ N.val) (hd : β ∈ divergenceSet N)
    (hz : spontaneousMagnetization N β = 0) :
    Threshold.BoundaryState β (isotropicState N β) :=
  Threshold.boundary_state hN ((divergence_iff hN).mp hd) hz

end Common

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility
end
