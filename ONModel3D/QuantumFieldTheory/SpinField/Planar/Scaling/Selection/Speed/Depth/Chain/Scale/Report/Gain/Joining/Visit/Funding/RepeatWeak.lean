module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Repetition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Receiver

/-! Rebuild the weak field at the original protection and period, using the later stationary experiment. -/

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

open Precision.Seed.Bare.Rooted (field_family)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen_finite)
variable [Nonempty κ] {s : x.Session} {t : s.Record} (z : t.Sheet)
    {y : OrthonormalBasis (Fin x.s.rank) ℝ (fixedEigen (Spectrum.measured hν hS hp hw hQ).system (Spectrum.measured hν hS hp hw hQ).orthogonal 3)}
    (hy : x.s.setup.orthonormalBasis = y) {A₀ : ℝ}
    {B : Display hν S p (Spectrum.measured hν hS hp hw hQ) y M (L.a*k₀) A₀ A₀ C₀}
    (e : Orbit.Pairing B L.A)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (hk : 0 < k₀)
    (hpow : ∃ l > (0:ℕ), width (tri (L.a*k)) = (3^(L.a*k₀))^l)
    {μ : Wide} (hm : 0 < μ.val) (hu : μ.val < ω.outer.val)

include hy hs hk hpow hm in
theorem present_weak_again :
    ∃ (D : Module.End (MvPowerSeries (Fin x.s.rank) ℝ) (Fin B.n → MvPowerSeries (Fin x.s.rank) ℝ))
      (Y : Flow.Family → MvPowerSeries (Fin x.s.rank) ℝ), FieldPrint e.t x.W D Y ∧
      Orbit.Presented.{0} e.t e.J z.V D Y t.b μ (hu.le.trans ω.small) ∧
      ∃ P, Driven x.s.coordinates.drift x.s.coordinates.inverse
        (fun n => period_basis x.W x.s.neutral n e.t) P := by
  subst y
  obtain ⟨D,Y,hF,_⟩ := field_family e.t e.J x.W
  obtain ⟨l,hl,he⟩ := hpow
  have hβ : 3^(L.a*k₀) = (3^L.a)^k₀ := pow_mul (3:ℕ) _ _
  exact ⟨D,Y,hF,Orbit.positive_power.{0} L x.s x.W e.t hS hp hQ x.smooth hs
    x.cubic hk hβ hl he ω.small x.first e.spacious e.points hF e.J z.V
    hm hu t.generates t.analytic⟩

theorem Repeat.thin_presented (j : Repeat x₀ k) (a : Paired x₀ q M)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    {s : j.next.Session} {t : s.Record} (z : t.Sheet) :
    ∃ D Y, FieldPrint a.pair.t j.next.W D Y ∧
      Orbit.Presented.{0} a.pair.t a.pair.J z.V D Y t.b a.thinPrice (a.thin_outer.le.trans ω.small) ∧
      ∃ P, Driven j.next.s.coordinates.drift j.next.s.coordinates.inverse
        (fun n => period_basis j.next.W j.next.s.neutral n a.pair.t) P :=
  present_weak_again z j.basis a.pair hs a.positive (j.multiple a) a.thin_pos a.thin_outer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
