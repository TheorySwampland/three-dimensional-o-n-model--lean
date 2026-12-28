module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Response

/-!
# Visibility and calibration of both probe components

A single nonzero shear amplitude sets the normalization of the
one-leg Ward identity. Orthogonal projection is still carried out
using the bare probes, so the degree is shared by both components.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Construction.Displacement

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {U : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ B : ℝ}

theorem visible_of_amplitude (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν) (hB : B ≠ 0)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hM : Multiplicity K Δ) :
    ∃ p : ℝ, 3 < p ∧ p ≤ 4 ∧ ∀ c : Part, Gap.Visible ν z (bareProbe K Δ) c p :=
  visible_uniform hν hS h ht hs (WardFlux.Single.legLaw hν hS h hB hb) hM

theorem visible_of_shear (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν)
    (hB : sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) ≠ 0)
    (hM : Multiplicity K Δ) :
    ∀ c, ∃ p, 3 < p ∧ Gap.Visible ν z (bareProbe K Δ) c p :=
  visible_of_pure hν hS h ht hs
    (WardFlux.Single.legLaw hν hS h hB (Shear.square_tendsto hν hS h)) hM

theorem identified_of_amplitude (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν) (hB : B ≠ 0)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hM : Multiplicity K Δ) :
    ∃ p : ℝ, 3 < p ∧ p ≤ 4 ∧ ∀ c : Part, ∃ A : ℝ, Identified ν (magneticTests z) Δ c p A := by
  obtain ⟨p,hp,hp',hv⟩ := visible_of_amplitude hν hS h ht hs hB hb hM
  exact ⟨p,hp,hp',fun c => Shell.magnetic_identified hν hS h ht hB hb
    ((hv c).calibrated hν hS h hB)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
