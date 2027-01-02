module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Applied.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Calibration

/-! Keep the axis, its speed and both measured horizons together with the signed experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial

open Critical Filter MeasureTheory NonGaussian Stress Reference
open Meet.Restart (joint)
open Meet.Restart.Tagged (reader)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Arranged Invariant bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Period.Magnetic (Trigonometric)
open Selection.Letter.Packet.Field (rebase)
open Selection.Letter.Packet.Field.Radial (of_measured)
open Selection.Letter.Packet.Sensor (step)
open Chain.Scale.Report.Gain.Ladder (tri Runs Selected)
open Chain.Scale.Report.Gain.Carrier.Common (HarmonicStart)
open UniqueCFT.Report (Law)

open Chain.Scale.Cap.Physical (Stationary stationary_packet tolerance)
open Chain.Scale.Report.Gain.Joining.Packet (Valid)
open Selection.Return.Local.Smooth (Available)
open scoped Topology
open Equator.Law (dimension)
open Selection.Letter.Period.Magnetic.Short.Free (Fields physical_fields)
open Network.Eliminate (low)
open Chain.Scale.Report.Gain.Ladder (width_tri)
open Selection.Letter.Packet.Field (Model)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {η ε' : ℝ}

open Chain.Scale.Report.Gain.Joining.Calibration.Stationary (Support)
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (First Provides)
open Network.Flow (Spectrum)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Aligned Comparisons)
open Radial.Magnetic.Actual.Bridge (TracedAdmits)
open scoped Classical

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

open Chain.Scale.Cap.Physical (Layout CanChoose)
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable (ReadsFirst reads_at_multiples)
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable.Spatial (Generates)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector sector_finite)
open Selection.Letter.Period.Magnetic.Placement (loss)
open Network.Flow (Wide)

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}


open Chain.Scale.Cap.Physical (CutWidths)

open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted.Stable
open Chain.Scale.Cap.Physical (Tolerances)

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}

local notation "Δ₀" => dimension p Q
local notation "sp₀" => Spectrum.measured hν hS hp hw hQ

open Chain.Scale.Report.Gain.Joining.Experiment (Visits)
open Chain.Scale.Cap.Physical (calibrationLevel calibrationLevel_ge Modes)
open Chain.Scale.Report (layers)
open Radial.Magnetic.Actual.Bridge (Calibration)
open Radial.Magnetic.Actual.Update (Layers)
open Selection.Layer (displacement)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen_finite)
open Real (log)

variable [FiniteDimensional ℝ (low Q (dimension p Q) 3)] (x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k)

local notation "m₀" => tri (L.a*k)
local notation "Δ₁" => ((width m₀:ℝ)^Δ₀)
local notation "ℓ₀" => log (width m₀)
local notation "s₀" => log (width 1)
local notation "g₀" => Chain.axis ν S p Q m₀ 1
local notation "Z₀" => Lookup.letters hν S x.h x.ψ x.ξ x.g m₀ Δ₁ x.t x.D 1
local notation "D₀" => displacement x.s.coordinates.detector (layers Z₀)

structure Session where
  countable : (g₀).IsCountablyGenerated
  live : (g₀).NeBot
  accepted : ∀ᶠ i in g₀, Chain.accepted ν x.g m₀ Δ₁ x.t 1 i
  admits : ∀ a b, Network.Flow.Grade.Survey.Admits (sp := sp₀) x.W x.s.setup.orthonormalBasis
    a b L.A (width m₀)
  β : ℝ
  power : 0 < β
  G : ℝ → ℝ
  envelope : Envelope G ℓ₀
  bound : ∀ i, Bound G β (measurement ν S p i ∘ spacing)
  converges : ∃ r : ℕ → Modes x.v, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[g₀] D₀
  uniform : Uniform g₀ (Speed.cost G β s₀ ℓ₀) 2
  reserve : Reserve g₀ (Speed.cost G β s₀ ℓ₀)
  F : ℕ → Layers (A × Tag.Bits)
  b : ℝ
  positive : 0 < b
  visits : Visits hν S p Q Δ₀ x.c 1 x.v.U.letter x.v.K (reader x.h x.ψ x.ξ)
    x.v.W x.route Z₀ b x.η
  C : Calibration hν x.ε x.η (calibrationLevel hν) x.s g₀
    (Radial.Measured.cost D₀ (Speed.cost G β s₀ ℓ₀) 1) Z₀ positive x.route F
  J : ℕ → ℝ
  J' : ℕ → ℝ
  nested : C.Nested J J'

variable {x} (a : x.Session)

theorem Session.cost_pos (i : ℕ) : 0 < Speed.cost a.G a.β s₀ ℓ₀ i :=
  add_pos_of_nonneg_of_pos (a.envelope.nonneg _) (Speed.error_pos _ _)

theorem Session.certified :
    (Radial.Magnetic.Word.Fold.Potential.Exact.profile a.C).Certified :=
  Radial.Magnetic.Word.Fold.Potential.Exact.certified a.C x.errors.potential (calibrationLevel_ge hν)

include a in
theorem Session.range : 0 < ℓ₀ := Chain.log_width a.C.positive

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
