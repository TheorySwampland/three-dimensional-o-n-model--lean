module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Repeat.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live.Translate

/-! The repeated experiment uses its own stationary curve at the original wide aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Repeat

open Paired (Column Tariff)
open scoped Paired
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
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k M k₀ : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension p Q) 3)]

variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote (Spectrum.measured hν hS hp hw hQ)}

variable {a : Paired x q M}

local notation "r₂" => Subtype.val (scale a.B.X.F a.R.ℓ)
local notation "J₀" => a.B.J.atWidth a.B.t.result.solution.steady a.R.μ (a.R.less.le.trans a.R.small)

open Shield.Spectator.Family (along_zero along_analytic)
open Precision.Seed.Bare.Rooted (paired_widths)
open Experiment (Direction)
open QFTInfra.Foundation

variable {j₁ : Repeat x k₀}
    {c : Column a} {pad : A × Tag.Bits} {k₁ q₁ q₂ : ℝ}
    {u : Tariff c pad k₁ q₁ q₂}
    {s : j₁.next.Session} {t : s.Record} {z : t.Sheet} {v : Motion j₁ a z}
    {ι' : Type} [Fintype ι'] {π : (ι' → ℝ) → Modes j₁.v} (d : Insertion j₁ u v π)

local notation "dc" => j₁.design.setup.orthonormalBasis.toBasis.equivFunL.toContinuousLinearMap
local notation "Γ" => dc ∘ π
local notation "φ₀" => fun b : Modes j₁.v => fun j => t.b j (dc b)
local notation "V₁" => Direction φ₀ π
local notation "v₀" => fun i : V₁ => fun τ : ℝ => Acceleration.Start.Realization.Probe.vector v.B Γ (τ • i.val) i.val
local notation "u₀" => r₂*(1/2+a.R.δ)

open Shield.Frontier.Letter.Activation.Route.Trace.Component.Address (Translates)

set_option maxHeartbeats 3000000 in
theorem Insertion.translates (i : V₁) :
    Translates (θ := a.R.θ)
      (paired_widths a.B.t J₀ a.R.less a.R.small (along_zero d.base i.val)
        (along_analytic d.analytic i.val)).1
      a.B.t.result.solution (v₀ i) u₀ r₂ d.B₂ (r₂*a.B.u) (𝓝[≠] (0:ℝ)) id := by
  obtain ⟨_,_,he,h,_⟩ := d.along i
  exact Live.translates (hw := a.R.less) (hθ := a.R.small) h
    a.B.spacious a.B.points a.pair.strongVacuum he (v₀ i)
    d.room d.setup d.bulk (r₂*a.B.u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Repeat
end
