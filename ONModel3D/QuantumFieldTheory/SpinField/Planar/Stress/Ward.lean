module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Bound

/-! The full single-insertion Ward identity from mutually separated magnetic
windows and a local estimate. Every parameter is taken from the specified
conformal magnetic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open Critical.Interaction Scaling QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}

/-- A necessary and sufficient condition in the original normalization. -/
theorem ward_criterion (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsStressInsertion G Δ B T) :
    Ward μ Δ T ↔ WardSeparated μ Δ T ∧ WardThinInsertion T :=
  ward_iff_separated_and_thin (wardMoments_of_limit h.convergence) h.moments h.covariance
    (by linarith [h.upper]) hT

/-- Quantitative form using the two-small-window estimate for the insertion.
No small-window estimate for magnetic moments is required as input. -/
theorem ward_of_contact_bound (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsStressInsertion G Δ B T) (hsep : WardSeparated μ Δ T)
    (hsmall : WardSmallInsertion Δ T) : Ward μ Δ T :=
  ward_of_separated_of_small (wardMoments_of_limit h.convergence) h.moments h.covariance
    (by linarith [h.upper]) hT hsep hsmall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
