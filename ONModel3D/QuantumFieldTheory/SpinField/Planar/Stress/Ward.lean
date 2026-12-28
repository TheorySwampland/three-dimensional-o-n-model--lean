module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Flux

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

/-- A flux formula at magnetic points, the signed tail of point splitting on
strain tests, and the two-window estimate give the full distributional identity. -/
theorem ward_of_boundary_limit (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (hb : HasSplitBound G Δ B) (ht : IsStressInsertion G Δ B T)
    (he : WardFlux.HasStrainTail G Δ B) (hq : WardFlux.HasBoundaryLimit G K Δ)
    (hs : WardSmallInsertion Δ T) : Ward μ Δ T := by
  have ha : WardFlux.MagneticSmooth K := fun n l x hx => (h.analytic n l x hx).contDiffAt
  exact ward_of_contact_bound h ht (WardFlux.separated (wardMoments_of_limit h.convergence)
    h.moments ha hg hp hb ht he hq) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
