module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Present
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Ray

/-! Keep the same high chart and analytic velocity on all the stationary arcs of the actual zero set, with transport at the charged width. -/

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

namespace Package

structure Motion (a : Package x q M) {s : x.Session} {t : s.Record} (z : t.Sheet) where
  D : Module.End (MvPowerSeries (Fin x.s.rank) ℝ) (Fin a.B.n → MvPowerSeries (Fin x.s.rank) ℝ)
  Y : Flow.Family → MvPowerSeries (Fin x.s.rank) ℝ
  f : (Fin x.s.rank → ℝ) → Table.Map a.B.t.frame.Tone
  B : (Fin x.s.rank → ℝ) → (Fin x.s.rank → ℝ) →L[ℝ] Fin x.s.rank → ℝ
  printed : FieldPrint a.B.t x.W D Y
  finite : ∀ n, FieldChart a.B.t a.B.J x.W D Y n a.R.μ f
  base : f 0 = a.B.t.frame.slice a.B.t.gain.sheet a.R.μ.width
  analytic : AnalyticAt ℝ f 0
  driven : Driven x.s.coordinates.drift x.s.coordinates.inverse
    (fun n => period_basis x.W x.s.neutral n a.B.t) B
  arc : ∀ c : ℝ → Fin x.s.rank → ℝ, c 0 = 0 → AnalyticAt ℝ c 0 →
    Orbit.OnArc.{0} a.B.t
      (a.B.J.atWidth a.B.t.result.solution.steady a.R.μ (a.R.less.le.trans a.R.small)) z.V t.b
      a.R.μ (a.R.less.le.trans a.R.small) f c

theorem motion [Nonempty κ] (a : Package x q M)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    {s : x.Session} {t : s.Record} (z : t.Sheet) : Nonempty (Motion a z) := by
  obtain ⟨D,Y,hF,⟨f,hf,ha⟩,B,hB⟩ := a.presented hs z
  exact ⟨⟨D,Y,f,B,hF,hf,(hf 0).1.weak.base,(hf 0).1.weak.analytic,hB,
    fun c h₀ hc => (ha c h₀ hc).atWidth⟩⟩

end Package

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
