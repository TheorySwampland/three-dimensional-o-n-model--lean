module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Uniform

/-! # Magnetic charge realization and cubic nullity -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Construction.Displacement.Report (SingleBox)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {n : ℕ → ℕ} {c : Part} {Z : Local c n}

/-- The angular and harmonic tests are consequences of the action and
the mixed readings of the same charge realization. -/
theorem endpointCondition (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (c : Part) :
    EndpointCondition ν z c Δ B := by
  intro n E _ _ P F
  exact F.endpoint hS h fun _ hx _ _ _ hp hs he _ =>
    Gap.Free.Multipole.collision hS h F hx hp hs he

theorem realizes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (c : Part) : Class.Realizes ν z c Δ B :=
  EndpointCondition.realizes (endpointCondition hS h B c) hν hS h ht hB hb

theorem closedAt (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν) (c : Part) : ClosedAt ν (magneticTests z) c 3 :=
  EndpointCondition.closedAt (endpointCondition hS h B c) hν hS h ht hB hb hs

theorem null (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν) (hn : Tendsto n atTop atTop)
    (hd : Z.source.Degree 3) (hi : Z.Invisible ν (magneticTests z)) :
    Z.source.Null :=
  null_of_closed (predictionComparison ht) (closedAt hν hS h ht hB hb hs c) hn hd hi

/-- Both cubic types have the same strictly positive margin in degree. -/
theorem gap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c, ClosedAt ν (magneticTests z) c (3 + δ) :=
  common_interval (predictionComparison ht) (closedAt hν hS h ht hB hb hs)

/-- The margin works uniformly over all larger prediction radii,
including radii that vary with the mesh. -/
theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hs : SingleBox ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : Part) (n : ℕ → ℕ), Tendsto n atTop atTop →
      ∀ Z : Local c n, Z.source.Degree (3+δ) → Z.Invisible ν (magneticTests z) →
      ∀ u : ℝ, 0 < u → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop, ∀ k : ℕ, ⌊u * n j⌋₊ ≤ k → prediction (Z.X j) k < ε := by
  obtain ⟨δ,hδ,hc⟩ := gap hν hS h ht hB hb hs
  exact ⟨δ,hδ,fun c _ hn _ hd hi _ hu _ he =>
    uniform_prediction (predictionComparison ht) (hc c) hn hd hi hu he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
