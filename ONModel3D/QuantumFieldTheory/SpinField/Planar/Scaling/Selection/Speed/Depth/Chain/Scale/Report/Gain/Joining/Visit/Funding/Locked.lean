module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Admit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Generated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Chosen.Anchor

/-! Choose the priced weak width first, generate the actual strong schedule there, then realize the paired trial on a common multiple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.BaseTrial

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
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted (Anchored FieldFamily field_family)
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
  (preWidth preWeak Pairing Quote Display Register Block outerProtection)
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

open Chain.Scale.Cap.Physical (choose_tolerance)
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
  (large_period acquire_twin)

theorem locked (b : base₀)
    (hb : ∀ᶠ k in atTop, b.Permits hθ k ∧ ∀ x : trial k, x.toBaseTrial = b → x.Twin)
    (hgen : b.generates) (q : Quote sp₀) (M : ℕ) (hM : 1025 ≤ M) :
    ∃ k, ∃ x : trial k, x.toBaseTrial = b ∧ ∃ a : x.Paired q M,
      a.R.μ.val = preWeak a.pair.t.frame (a.pair.bid q).width ω.outer σ := by
  obtain ⟨k₀,⟨hk₀,hTwin⟩,hlargest⟩ := (hb.and (large_period L.depth L.A)).exists
  obtain ⟨x,hx⟩ := hk₀.first
  have ht := hTwin x hx
  subst b
  obtain ⟨C₀,B,pair,hc,hi,ho,hj,_⟩ := acquire_twin x.gap ht M L.protect q
  obtain ⟨μ,θ,hμ,hh,hlt,hs,hn,hq,hl,hprice⟩ := pair.settled q ω.positive x.positive
  obtain ⟨v,hv,ha₀⟩ := B.anchored_at hgen (choose_tolerance hν hS hp hw).choose_spec.2
    x.errors.design hp hw hQ rfl x.positive x.gap x.band hi ho hμ hh hlt hs hl
  obtain ⟨k,_,h,⟨_,hA⟩,R,Z,h₁,h₂,hL,hH,ha,hd,hpw,hz⟩ :=
    B.configure_at ha₀ hv hμ hh hl rfl x.index
      (fun k => x.toBaseTrial.Permits hθ k) (hb.mono fun _ e => e.1)
  refine ⟨k,h.adopt_at q hM x.index B pair hlargest hc hi ho hj hA R Z ?_ ?_
    hL hH ha hd hpw ?_ hz⟩
  · rw [h₂]
    exact hn
  · rw [h₂]
    exact hq
  · rw [h₁]
    exact hprice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.BaseTrial
end
