module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live.Invariant

/-! Use the wide insertion and the strong physical frame at every direction of the same stationary family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired

open Critical Filter MeasureTheory NonGaussian Stress Reference
open Recovery.Letter Recovery.Layer.Match
open Chain.Scale.Cap.Physical (Layout CutWidths)
open Equator.Law (dimension)
open Network.Eliminate (low)
open Network.Flow (Spectrum Wide)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector)
open Chain.Scale.Report.Gain.Joining
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit (Quote)
open scoped Classical Topology

set_option maxHeartbeats 2200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 250000
open Network
open Calibration.Parent.Seed
open Chain.Scale.Cap.Physical (Modes)
open Network.Flow.Slot (scale)
open Acceleration
open Chain.Scale.Report.Gain

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}
    {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}
    {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k M : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension p Q) 3)]

variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote (Spectrum.measured hν hS hp hw hQ)}

variable {a : Paired x q M}

local notation "r₂" => Subtype.val (scale a.B.X.F a.R.ℓ)

open Shield.Frontier.Letter.Activation.Route.Trace.Component.Address (balancedRoot)
open Experiment (Direction)
open QFTInfra.Foundation

variable {c : Column a} {pad : A × Tag.Bits} {k₁ q₁ q₂ : ℝ}
    {u : Tariff c pad k₁ q₁ q₂}
    {s : x.Session} {t : s.Record} {z : t.Sheet} {v : Motion a z}
    {ι' : Type} [Fintype ι'] {π : (ι' → ℝ) → Modes x.v} (d : Insertion u v π)

local notation "dc" => x.s.setup.orthonormalBasis.toBasis.equivFunL.toContinuousLinearMap
local notation "φ₀" => fun b : Modes x.v => fun j => t.b j (dc b)
local notation "V₁" => Direction φ₀ π
local notation "N₀" => a.strongTuning

local notation "root" => fun i : V₁ =>
  balancedRoot (G := a.B.X.F) (T := N₀) (d.seam i) d.room d.setup d.bulk a.R.less (r₂*a.B.u) a.R.H

set_option maxHeartbeats 3000000 in
theorem Insertion.invariant (i : V₁) :
    Turn.Seed.Invariant (root i) := by
  obtain ⟨_,_,he,h,_⟩ := d.along i
  exact Live.invariant (hw := a.R.less) (hθ := a.R.small) h
    a.B.spacious a.B.points a.pair.strongVacuum he (d.seam i)
    d.room d.setup d.bulk (r₂*a.B.u) d.wide a.R.H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
