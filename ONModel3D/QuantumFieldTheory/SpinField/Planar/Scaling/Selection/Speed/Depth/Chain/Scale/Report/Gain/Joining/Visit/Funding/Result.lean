module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Pair.Twin

/-! Choose a sufficiently long common period before issuing the bid, then realize the armed channel at an exact multiple of that period. -/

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
  (Pairing Quote Display Register Block outerProtection)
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

open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
  (large_period acquire_twin)

theorem paired (b : base₀)
    (hb : ∀ᶠ k in atTop, b.Permits hθ k ∧ ∀ x : trial k, x.toBaseTrial = b → x.Twin)
    (q : Quote sp₀) (M : ℕ) (hM : 1025 ≤ M) :
    ∃ k, ∃ x : trial k, x.toBaseTrial = b ∧ Nonempty (x.Paired q M) := by
  obtain ⟨k₀,⟨hk₀,hTwin⟩,hlargest⟩ := (hb.and (large_period L.depth L.A)).exists
  obtain ⟨x,hx⟩ := hk₀.first
  have ht := hTwin x hx
  subst b
  obtain ⟨C₀,B,pair,hc,hi,ho,hj,hs⟩ := acquire_twin x.gap ht M L.protect q
  let q₁ : Quote sp₀ := fun _ _ _ _ => pair.bid q
  obtain ⟨k,_,h,⟨_,hA⟩,R,Z,hn,hq,hL,hH,ha,hd,hpw,hz⟩ := B.configure q₁ hs rfl
    x.index (fun k => x.toBaseTrial.Permits hθ k) (hb.mono fun _ e => e.1) ω.positive
  exact ⟨k,h.adopt_pair q hM x.index B pair hlargest hc hi ho hj hA R Z hn hq hL hH ha hd hpw hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.BaseTrial
end
