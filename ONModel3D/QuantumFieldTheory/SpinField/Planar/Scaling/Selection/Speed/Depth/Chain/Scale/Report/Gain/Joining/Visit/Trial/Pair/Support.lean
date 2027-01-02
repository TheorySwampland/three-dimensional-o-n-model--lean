module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Provision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Certificate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.External
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Arithmetic

/-! Keep the actual physical column and both sphere prices together with the terminal account that fixed the deletion constants. -/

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

open Seed.Cap.Occupied
open Seed.Cap.Occupied.Quote (fineLoss fineLoss_half thin thin_half trim)
local notation "weak₀" => weakQuote ω.outer σ quote₀

namespace MeasuredTrial.Paired

variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}


variable {q : Calibration.Parent.Seed.Orbit.Quote (Spectrum.measured hν hS hp hw hQ)}
    {a : x.Paired q 1026}

open QFTInfra.Foundation (Point)

structure Support (a : x.Paired q 1026) (K : ℕ) (C c : ℝ) where
  r : a.Authority
  weak : a.R.μ.val = preWeak a.pair.t.frame (a.pair.bid quote₀).width ω.outer σ
  paid : Plane.demand sp₀ weak₀ a.pair.t a.B.d a.B.u
    (outerProtection L.A (L.a*a.previous)) ≤ r.m.cost
  external : a.pair.t.External hν S p
  column : a.Column
  positive : 0 < c
  priced : a.Priced c
  D : ℝ
  H : ℝ
  rate : ℝ
  mesh : Network.Mobius.Table.Mesh ν S p Q 1
  certificate : Shield.Spectator.Free.Certificate hν mesh a.B.X D H rate c
  B : ℝ
  lower : 1 ≤ B
  provision : Plane.Provision a.pair.t.frame (trim a.pair.t.gain a.pair.t.book a.R.μ.val r.m)
    (Plane.boundary a.pair.t.frame) B (3^(L.a*a.previous)) (tri (L.a*k)) K C
  account :
    let F := a.pair.t.frame
    let M := trim a.pair.t.gain a.pair.t.book a.R.μ.val r.m
    ∀ (g : Network.Flow.Grade.Raw a.pair.t.gain a.pair.t.book Plane.cold
        (max 1 ‖a.pair.t.gain.sheet‖) ‖Plane.matrix a.pair.t‖ Δ₀)
      {z : Point 2} {ρ s : ℝ} (v : Lens.View F z ρ), 0 < s →
      Observe.Account g v M s (Plane.boundary F) B M.loss M.loss_pos

theorem Authority.support (r : a.Authority)
    (hμ : a.R.μ.val = preWeak a.pair.t.frame (a.pair.bid quote₀).width ω.outer σ)
    (hpaid : Plane.demand sp₀ weak₀ a.pair.t a.B.d a.B.u
      (outerProtection L.A (L.a*a.previous)) ≤ r.m.cost)
    (he : a.pair.t.External hν S p) :
    ∃ K C c, Nonempty (a.Support K C c) := by
  obtain ⟨B,hB,K,C,hg,ha⟩ := r.provision hμ hpaid
  obtain ⟨o⟩ := a.supply
  obtain ⟨c,hc,D,H,q,m,hr⟩ := a.B.prepared.certificate hS hp hQ
  obtain ⟨c₁,hc₁,hcert,hweak⟩ := a.with_external hc he hr
  exact ⟨K,C,c₁,⟨r,hμ,hpaid,he,o,hc₁,hweak,D,H,q,m,hcert,B,hB,hg,ha⟩⟩

end MeasuredTrial.Paired

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
