module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

/-! The inputs to the norm estimates and finite representatives are
furnished by the same magnetic scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space boundedOrbit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}

theorem magneticLaw (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : MagneticLaw μ K Δ := by
  have hc := magneticExtension_conformal hν hS h
  exact ⟨wardMoments_of_limit h.convergence, h.covariance, h.moments, hc,
    boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hc⟩

theorem exists_table (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (p : ℝ) {v : Space (magneticExtension K) Δ} (hv : Mode (magneticExtension K) Δ 3 v) :
    ∃ N : ℕ, ∃ A : Table (Fin N), A.Represents (magneticExtension K) Δ p v := by
  obtain ⟨N, a, c, hw⟩ := magnetic_representative hν hS h ht p v
  exact ⟨N, Table.ofWords a c, Table.ofWords_valid _ _, hv, hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
