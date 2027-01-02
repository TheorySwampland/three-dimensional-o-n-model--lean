module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Alignment

/-! Retain the original transport, inverse, slot price, and column, while running the full arc from the later stationary field. -/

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
    {x₀ : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k₀}


namespace Repeat

structure Motion (j : Repeat x₀ k) (a₀ : Paired x₀ q M) {s : j.next.Session}
    {t : s.Record} (z : t.Sheet) where
  D : Module.End (MvPowerSeries (Fin x₀.s.rank) ℝ) (Fin a₀.B.n → MvPowerSeries (Fin x₀.s.rank) ℝ)
  Y : Flow.Family → MvPowerSeries (Fin x₀.s.rank) ℝ
  f : (Fin x₀.s.rank → ℝ) → Table.Map a₀.B.t.frame.Tone
  B : (Fin x₀.s.rank → ℝ) → (Fin x₀.s.rank → ℝ) →L[ℝ] Fin x₀.s.rank → ℝ
  printed : FieldPrint a₀.B.t j.next.W D Y
  finite : ∀ n, FieldChart a₀.B.t a₀.B.J j.next.W D Y n a₀.R.μ f
  base : f 0 = a₀.B.t.frame.slice a₀.B.t.gain.sheet a₀.R.μ.width
  analytic : AnalyticAt ℝ f 0
  driven : Driven j.next.s.coordinates.drift j.next.s.coordinates.inverse
    (fun n => period_basis j.next.W j.next.s.neutral n a₀.B.t) B
  arc : ∀ c : ℝ → Fin x₀.s.rank → ℝ, c 0 = 0 → AnalyticAt ℝ c 0 →
    Orbit.OnArc.{0} a₀.B.t
      (a₀.B.J.atWidth a₀.B.t.result.solution.steady a₀.R.μ
        (a₀.R.less.le.trans a₀.R.small)) z.V t.b
      a₀.R.μ (a₀.R.less.le.trans a₀.R.small) f c

theorem motion [Nonempty κ] (j : Repeat x₀ k) (a₀ : Paired x₀ q M)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    {s : j.next.Session} {t : s.Record} (z : t.Sheet) :
    Nonempty (j.Motion a₀ z) := by
  obtain ⟨D,Y,hF,⟨f,hf,ha⟩,B,hB⟩ := present_again z j.basis a₀.B hs
    a₀.positive (j.multiple a₀) a₀.R.positive a₀.width (Orbit.outer_le L.protect _)
  exact ⟨⟨D,Y,f,B,hF,hf,(hf 0).1.weak.base,(hf 0).1.weak.analytic,hB,
    fun c h₀ hc => (ha c h₀ hc).atWidth⟩⟩

end Repeat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
