module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Repeat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Delay
import Mathlib.Tactic.Positivity

/-! Choose a later registered trial only after the first trial has supplied its own prices. Both registrations use the same original reader and the same stationary basis. -/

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


open Orbit (preWeak acquire_late)
open Chain.Scale.Cap.Physical (choose_tolerance)

namespace Paired

variable (a₀ : Paired x₀ q M)

include a₀ in
theorem period_large :
    131072 * L.A ≤ ((3^(L.a*k₀):ℕ):ℝ) := by
  obtain ⟨l,hl,he⟩ := a₀.power
  rw [← width_tri,he]
  refine a₀.separated.trans (Nat.cast_le.mpr ?_)
  simpa only [pow_one] using Nat.pow_le_pow_right
    (by positivity : 0 < (3^(L.a*a₀.previous):ℕ)) (show 1 ≤ l from hl)

end Paired

theorem Twin.next_trial (ht : x₀.Twin)
    (hb : ∀ᶠ k in atTop, x₀.toBaseTrial.Permits hθ k ∧
      ∀ x : trial k, x.toBaseTrial = x₀.toBaseTrial → x.Twin)
    (hg : x₀.toBaseTrial.generates)
    {q' : Quote sp₀} {M₁ : ℕ} (a₀ : Paired x₀ q' M₁)
    (q : Quote sp₀) (M : ℕ) (hM : 1025 ≤ M) (j₀ : ℕ) :
    ∃ k, ∃ j : Repeat x₀ k, j.next.Twin ∧ ∃ a : Paired j.next q M,
      a.R.μ.val = preWeak a.pair.t.frame (a.pair.bid q).width ω.outer σ ∧
      a.previous = k₀ ∧ j₀ ≤ a.B.j := by
  obtain ⟨C₀,B,pair,hc,hi,ho,hj,hj₀,_⟩ := acquire_late x₀.gap ht M L.protect q j₀
  obtain ⟨μ,θ,hμ,hh,hlt,hs,hn,hq,hl,hprice⟩ := pair.settled q ω.positive x₀.positive
  obtain ⟨v,hv,ha₀⟩ := B.anchored_at hg (choose_tolerance hν hS hp hw).choose_spec.2
    x₀.errors.design hp hw hQ rfl x₀.positive x₀.gap x₀.band hi ho hμ hh hlt hs hl
  obtain ⟨k,_,⟨h,ht'⟩,⟨_,hA⟩,R,Z,h₁,h₂,hL,hH,ha,hd,hpw,hz⟩ :=
    B.configure_at ha₀ hv hμ hh hl rfl x₀.index
      (fun k => x₀.toBaseTrial.Permits hθ k ∧ ∀ w : trial k,
        w.toBaseTrial = x₀.toBaseTrial → w.Twin) hb
  obtain ⟨w,s,hw',hp₀,z,W,hverified,hcu,hseed,_,_,hy,_,hf,harmed⟩ := h.armed hA hz
  let j : Repeat x₀ k := ⟨h,w,s,hw',hp₀,z,W,hverified,hcu,hseed,hpw⟩
  refine ⟨k,j,ht' _ j.base,attach_late j.next q hM x₀.index hy B pair a₀.period_large
    hc hi ho hj hj₀ hf R Z ?_ ?_ hL hH ha hd hpw ?_ harmed⟩
  · rw [h₂]
    exact hn
  · rw [h₂]
    exact hq
  · rw [h₁]
    exact hprice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
