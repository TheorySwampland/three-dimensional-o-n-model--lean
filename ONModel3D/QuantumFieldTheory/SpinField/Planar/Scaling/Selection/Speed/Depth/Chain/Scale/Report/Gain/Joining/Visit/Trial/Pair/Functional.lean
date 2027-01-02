module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Reserved
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Functional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Recover the bilinear functional on the original measured template and both retained arguments of the registered supply. -/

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
open Network.Flow.Slot (Mass point)
open Letter.Period.Magnetic.Initial (Tested)
open Calibration.Parent.Seed.Orbit (inner_le)

theorem Authority.functional (r : a.Authority)
    (hμ : a.R.μ.val = preWeak a.pair.t.frame (a.pair.bid quote₀).width ω.outer σ)
    (hpaid : Plane.demand sp₀ weak₀ a.pair.t a.B.d a.B.u
      (outerProtection L.A (L.a*a.previous)) ≤ r.m.cost) :
    ∀ b < (1/2:ℝ), ∀ {c : Point 2} {ρ : ℝ} (v : Lens.View a.pair.t.frame c ρ),
    ∃ ψ : Mass a.B.X.F b →L[ℝ] Mass a.B.X.F b →L[ℝ] ℝ,
      (∀ z, Tested (ψ.flip z)) ∧ (∀ z, Tested (ψ z)) ∧
      ∀ x y, ψ (point a.R.θ x) (point a.R.θ y) =
        Plane.row (Plane.zeroSample a.pair.t Plane.cold) v
          (Plane.margin a.pair.t.frame (Plane.boundary a.pair.t.frame) ρ) (x,y) := by
  intro b hb c ρ v
  obtain ⟨hp,hprice⟩ := r.reserved hμ hpaid
  have h := hprice b hb
  have hg : 16 * (Plane.boundary a.pair.t.frame * a.pair.t.frame.period) ≤ r.m.guard := by
    rw [Plane.protection a.pair]
    exact r.ready.guard.ge
  have hu : 0 < Plane.boundary a.pair.t.frame := by
    rw [Plane.protection a.pair]
    exact (by norm_num : (0:ℝ) < 4096).trans_le (L.protect.trans (inner_le L.protect _))
  exact Plane.functional (v := v) (p := Plane.zeroSample a.pair.t Plane.cold)
    (M := trim a.pair.t.gain a.pair.t.book a.R.μ.val r.m)
    hp hb h.guard h.ratio h.period hg le_rfl h.cost hu r.fine.mark_eq a.fine_room

end MeasuredTrial.Paired

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
