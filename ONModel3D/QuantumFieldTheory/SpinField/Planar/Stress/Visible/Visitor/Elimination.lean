module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Result

/-!
# Excluding a second primary stress tensor

The reference tensor is in bare units. Its orthogonal remainder has
zero rigid charges, whereas the active tensor in the annulus uses
the measured Ward normalization.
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

theorem multiplicity (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hSimple : Fusion.Odd.Simple K Δ)
    (hLocal : WardFlux.Single.LocalLaw (Shear.Single.ordered K Δ B) K Δ) :
    Multiplicity K Δ := by
  intro hc hb W J hW hw hJ ho hn
  have hr : Mirror.RigidZero (magneticExtension K) Δ (Mirror.values J) :=
    Mirror.rigid_zero hν hS h ht hSimple hc hb hW hw hJ ho hn
      (Shear.bareUnit_ne (one_half_pos.trans h.lower))
  exact Stress.Collision.tensor_zero hν hS h ht hLocal hc hb hJ hr

theorem visible_of_local (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν) (hSimple : Fusion.Odd.Simple K Δ)
    (hLocal : WardFlux.Single.LocalLaw (Shear.Single.ordered K Δ B) K Δ) :
    ∃ p : ℝ, 3 < p ∧ p ≤ 4 ∧ ∀ c : Part, Gap.Visible ν z (bareProbe K Δ) c p :=
  visible_uniform hν hS h ht hs
    (hLocal.leg (WardFlux.Single.fields hν hS h (WardFlux.Single.conserved hν hS h B)))
    (multiplicity hν hS h ht hSimple hLocal)

theorem single_multiplicity (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    Multiplicity K Δ :=
  multiplicity hν hS h ht (Fusion.Odd.simple_of_conformal hν hS h)
    (WardFlux.Single.localLaw hν hS h hB hb)

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν) (hB : B ≠ 0)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    ∃ p : ℝ, 3 < p ∧ p ≤ 4 ∧ ∀ c : Part, Gap.Visible ν z (bareProbe K Δ) c p :=
  visible_of_amplitude hν hS h ht hs hB hb (single_multiplicity hν hS h ht hB hb)

theorem visible (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν)
    (hB : sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1) ≠ 0) :
    ∀ c, ∃ p, 3 < p ∧ Gap.Visible ν z (bareProbe K Δ) c p :=
  visible_of_shear hν hS h ht hs hB
    (single_multiplicity hν hS h ht hB (Shear.square_tendsto hν hS h))

/-- The two calibrated components have a common degree, with separate
bounds on their lattice representatives. -/
theorem identified (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν) (hB : B ≠ 0)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    ∃ p : ℝ, 3 < p ∧ p ≤ 4 ∧ ∀ c : Part, ∃ A : ℝ, Identified ν (magneticTests z) Δ c p A :=
  identified_of_amplitude hν hS h ht hs hB hb (single_multiplicity hν hS h ht hB hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
