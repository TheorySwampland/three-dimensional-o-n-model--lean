module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Physical.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Candidate

/-! The physical heat window from actual finite spin readings.
The only matching conditions are membership of the preparations,
detection at energy three and the three measured times. The radial
resolution used to prove this criterion is chosen internally. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured

open Critical MeasureTheory Filter Set
open NonGaussian (betaChi)
open Thermal
open Selection.Threshold Selection.Threshold.Transport
open Stress Stress.Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))

variable (F : ↥(clusterLaws ν S p) → Fiber) [∀ x, CompleteSpace (F x).E]
    (v : ∀ x, Spin.Test → (F x).E)
    (ha : ∀ x, Agrees x (F x).heat (v x))
    (hm : ∀ x i, v x i ∈ (F x).magnetic ⊓ (F x).invariant)
    (hs : ∀ x, Projection.Separates (F x).cubic (v x))

include hν hS hp ha hm hs

theorem multiplicity (x : ↥(clusterLaws ν S p)) :
    (F x).multiplicity = Radial.count d (symmetric hν hS hp d) x :=
  (family hν hS hp d).multiplicity_of_gram F v
    (fun y => (agrees_iff hν hS hp d y _ _).mp (ha y)) hm hs x

theorem window (hw : Equator.Rigid.Measured ν S p) :
    Nonempty (Rank.Window F (ℕ × Spin.Test)) := by
  choose σ d hd using fun y : ↥(clusterLaws ν S p) =>
    Dose.Recovery.spectral hν hS hp hw y.property
  exact (family hν hS hp d).window_of_gram F v
    (fun y => (agrees_iff hν hS hp d y _ _).mp (ha y)) hm hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Measured
end
