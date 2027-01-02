module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Calibration

/-! Use the directional charge with the actual base change on this
visit. Every fixed moment is controlled under the law of its own
preceding layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record

open Critical Filter MeasureTheory NonGaussian
open Equator.Law (dimension)
open Network
open Network.Flow (Spectrum Wide)
open Network.Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri)
open Chain.Scale.Cap.Physical (Layout Modes)
open Radial.Magnetic.Word
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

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

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable [FiniteDimensional ℝ (low Q (dimension p Q) 3)]
    {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {a : x.Session}

local notation "Δ₀" => dimension p Q
local notation "m₀" => tri (L.a*k)
local notation "s₀" => Real.log (width 1)
local notation "ℓ₀" => Real.log (width m₀)
local notation "g₀" => Chain.axis ν S p Q m₀ 1
local notation "Z₀" => Lookup.letters hν S x.h x.ψ x.ξ x.g m₀ ((width m₀:ℝ)^Δ₀) x.t x.D 1
local notation "D₀" => Selection.Layer.displacement x.s.coordinates.detector (Chain.Scale.Report.layers Z₀)
local notation "w₀" => Radial.Measured.cost D₀ (Speed.cost a.G a.β s₀ ℓ₀) 1

open Chain.Scale.Report (layers)
open scoped Chain.Scale.Nearby

variable [FiniteDimensional ℝ (Modes x.v)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes x.v → H} {sensor : Modes x.v → Reference.Reader (A × Tag.Bits)} {src : Modes x.v → Reference.Source}
    {c : Letter.Pattern (A × Tag.Bits) → ℝ} {Y₀ : (Fin x.s.rank → ℝ) → Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}
    {n : ℕ} {Φ : Reference.Family x.v.K x.s.coordinates.detector φ sensor src
      (Radial.Magnetic.Trace.table x.s.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Radial.Magnetic.Trace.TableData x.s.coordinates.drift (MvPowerSeries.subst x.s.coordinates.inverse ∘
      Letter.Center.Test.words x.v.estimates x.s.setup.dynamics.Q) c Y₀}
    (b : a.C.Reading a.J n Φ hT)

open Fold

theorem charged (d : Potential.Directions (Potential.Exact.profile a.C)
    x.s.setup.orthonormalBasis) (o : ℕ) :
    ∀ r ≥ 2, ∀ δ > (0:ℝ), ∀ᶠ z : ℕ × ℕ in TreeJet.late g₀ (Meet.Weight.actual w₀ a.J'),
      ∀ y : Modes x.v, ‖y‖ ≤ 1 → ∀ u : Modes x.v, ‖u‖ ≤ 1 →
        Potential.Posterior.Envelope (layers Z₀ z.1 (-(z.2:ℤ))) o (2*r) (Real.exp (δ*z.2))
          (Lag.charge d b.R z.1 z.2 y u) := by
  intro r hr δ hδ
  exact Lag.Panel.charge_envelope (p := Potential.Exact.profile a.C)
    d a.C.axis.speed a.nested.short b.response.growth b.response.zero o r hr hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
