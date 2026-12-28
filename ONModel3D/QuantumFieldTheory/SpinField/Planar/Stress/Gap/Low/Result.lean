module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Result

/-!
# The lower threshold from a single exterior window

Both wall comparisons use the same exponent supplied by the
four-arm estimate. This allows specialization without an auxiliary
arm hypothesis.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

open Construction.Displacement.Report (SingleBox)

theorem lower_of_singleBox (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) : LowerVacuum ν (magneticTests z) := by
  obtain ⟨_, ha, _, hc⟩ := fourthAndTail hν ht
  exact Low.lowerVacuum hν hS h ht hs hc ha

theorem closure_of_singleBox (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) (hr : CubicReduction ν (magneticTests z) c) :
    ClosedAt ν (magneticTests z) c 3 := by
  obtain ⟨_, ha, h4, hc⟩ := fourthAndTail hν ht
  exact Low.closure_of_gradient hν hS h ht hs hc ha h4 ha hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
