module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Thin

/-! Transfer the same weak motion to any smaller positive physical width chosen after the template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial

open Critical Filter MeasureTheory NonGaussian Stress Reference
open Meet.Restart.Tagged (reader)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field (rebase Model)
open Chain.Scale.Report.Gain.Ladder (tri width_tri)
open Chain.Scale.Cap.Physical (Stationary Layout CutWidths)
open Equator.Law (dimension)
open Network.Eliminate (low)
open Network.Flow (Spectrum Wide)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Chain.Scale.Report.Gain.Joining
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted (Anchored FieldFamily)
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
  (Quote Display Register Block outerProtection)
open scoped Classical Topology

set_option maxHeartbeats 3800000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 250000
open Network
open Precision.Seed.Bare.Rooted (FieldPrint FieldChart)
open Calibration.Parent.Seed
open Chain.Scale.Cap.Physical (Modes period_basis)
open Acceleration.Start.Realization.Probe (Driven)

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
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k M k₀ : ℕ} {σ C₀ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension p Q) 3)]

local notation "Δ₀" => dimension p Q
local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
local notation "trial" => MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A
local notation "base₀" => BaseTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ A

variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote (Spectrum.measured hν hS hp hw hQ)}

namespace Paired

structure Finer (a : Paired x q M) {s : x.Session} {t : s.Record} (z : t.Sheet)
    (ξ : Wide) (hξ : ξ.val < ω.outer.val) where
  D : Module.End (MvPowerSeries (Fin x.s.rank) ℝ) (Fin a.B.n → MvPowerSeries (Fin x.s.rank) ℝ)
  Y : Flow.Family → MvPowerSeries (Fin x.s.rank) ℝ
  f : (Fin x.s.rank → ℝ) → Table.Map a.pair.t.frame.Tone
  printed : FieldPrint a.pair.t x.W D Y
  finite : ∀ n, FieldChart a.pair.t a.pair.J x.W D Y n ξ f
  base : f 0 = a.pair.t.frame.slice a.pair.t.gain.sheet ξ.width
  analytic : AnalyticAt ℝ f 0
  arc : ∀ c : ℝ → Fin x.s.rank → ℝ, c 0 = 0 → AnalyticAt ℝ c 0 →
    Orbit.OnArc.{0} a.pair.t a.pair.J z.V t.b ξ (hξ.le.trans ω.small) f c

theorem finer_motion [Nonempty κ] (a : Paired x q M)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    {s : x.Session} {t : s.Record} (z : t.Sheet)
    {ξ : Wide} (h₀ : 0 < ξ.val) (hξ : ξ.val < ω.outer.val) : Nonempty (Finer a z ξ hξ) := by
  obtain ⟨D,Y,hF,_⟩ := a.weak
  obtain ⟨l,hl,he⟩ := a.power
  have hβ : 3^(L.a*a.previous) = (3^L.a)^a.previous := pow_mul (3:ℕ) _ _
  obtain ⟨⟨f,hf,ha⟩,_⟩ := Orbit.positive_power.{0} L x.s x.W a.pair.t hS hp hQ x.smooth hs
    x.cubic a.positive hβ hl he ω.small x.first a.pair.spacious a.pair.points hF a.pair.J z.V
    h₀ hξ t.generates t.analytic
  exact ⟨⟨D,Y,f,hF,hf,(hf 0).1.weak.base,(hf 0).1.weak.analytic,ha⟩⟩

end Paired

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
