module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Requested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Dual

/-! Register the primary model and its thinner observation using the same payment and working width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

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
  (innerProtection outerProtection weakQuote preWeak)
open scoped Classical Topology

set_option maxHeartbeats 3800000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 250000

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

local notation "quote₀" => Seed.Cap.Occupied.Quote.issue sp₀ (Seed.Cap.Occupied.Quote.basic sp₀)

open Seed.Cap.Occupied.Quote (dual basic Ready thin trim)
local notation "weak₀" => weakQuote ω.outer σ quote₀
local notation "dual₀" => dual sp₀ (basic sp₀) weak₀

namespace MeasuredTrial.Paired

variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}

structure Authority {q : Calibration.Parent.Seed.Orbit.Quote sp₀} (a : x.Paired q 1026) where
  m : Spherical.Projection.Registration.Model a.pair.t.frame
  affordable : m.cost ≤ a.B.X.F.cost
  ready : Ready a.pair.t.gain a.pair.t.book Q Δ₀ 1
    (innerProtection L.A (L.a*a.previous)) (a.pair.bid q).width m
  guard : 64*m.guard*a.pair.t.frame.period = outerProtection L.A (L.a*a.previous)
  protect : 2*m.guard ≤ a.B.X.F.protect
  narrow : a.R.μ.val < (a.pair.bid q).width.val
  fine : Ready a.pair.t.gain a.pair.t.book Q Δ₀ 1
    (innerProtection L.A (L.a*a.previous)) (thin a.pair.t.frame a.pair.t.book a.R.μ.val)
    (trim a.pair.t.gain a.pair.t.book a.R.μ.val m)
  loss : 32^3 * (trim a.pair.t.gain a.pair.t.book a.R.μ.val m).loss ≤ a.R.μ.val
  room : (thin a.pair.t.frame a.pair.t.book a.R.μ.val).val +
    (trim a.pair.t.gain a.pair.t.book a.R.μ.val m).loss ≤ a.R.μ.val

theorem authorize (a : x.Paired dual₀ 1026)
    (he : a.R.μ.val = preWeak a.pair.t.frame (a.pair.bid dual₀).width ω.outer σ) :
    Nonempty a.Authority := by
  have hz : a.R.μ.val = (weak₀) a.pair.t a.B.d a.B.u (outerProtection L.A (L.a*a.previous)) := he
  obtain ⟨m,hm,hr,hg,hf,hl,hs⟩ := Seed.Cap.Occupied.Quote.both a.pair
    (basic sp₀) weak₀ a.quoted L.protect (a.R.positive.trans_eq hz)
  have h := Seed.Cap.Occupied.Quote.opposite a.pair (p := basic sp₀) hr
  refine ⟨⟨m,hm,hr,hg.trans a.pair.outer,h.2,a.R.less.trans a.paid,?_,?_,?_⟩⟩
  · rw [hz]; exact hf
  · rw [hz]; exact hl
  rw [hz]; exact hs

end MeasuredTrial.Paired

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
