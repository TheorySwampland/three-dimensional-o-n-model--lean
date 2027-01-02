module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Authority
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Thin

/-! Fix the small spherical mesh on the already paid model. The tag, guard, and all supported prices come from the same authority. -/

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

open Seed.Cap.Occupied.Quote (trim fineLoss_half thin_half)
open Shield.Frontier.Letter.Activation.Route.Trace.Chart
  (same_period same_length same_price terminal firstFee lastFee first_lt Budget)
open Precision.Circuit.Prune.Optic (Fits)

namespace MeasuredTrial.Paired

variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Calibration.Parent.Seed.Orbit.Quote (Spectrum.measured hν hS hp hw hQ)}
    {a : x.Paired q 1026} (r : a.Authority)

local notation "μ₀" => trim a.pair.t.gain a.pair.t.book a.R.μ.val r.m
local notation "β₀" => firstFee a.R.μ
local notation "θ₀" => lastFee a.R.μ
local notation "X₀" => a.R.supply

theorem Authority.station (H : ℝ) :
    (μ₀).loss ≤ (β₀).val ∧ (β₀).val < (θ₀).val ∧
      ∃ (n : ℕ) (w : ℝ), 0 < n ∧ 0 < w ∧ w < 1/2 ∧
        (μ₀).radius*(1/(n:ℝ)) ≤ 1 ∧ (1+16*H)*(1/(n:ℝ)) ≤ 1 ∧
        Fits (μ₀) (X₀).F w n ∧
        Budget (μ₀) (X₀).F n (Network.Flow.Slot.scale a.pair.t.frame 0)
          (θ₀) a.R.μ (X₀).m.a := by
  refine ⟨fineLoss_half a.pair.t.frame a.R.positive,first_lt a.R.positive,?_⟩
  have hp : 64*(μ₀).guard*a.pair.t.frame.period ≤ a.B.X.F.protect :=
    (r.guard.trans a.B.protect.symm).le
  obtain ⟨n,w,hn,hw,h₁,h₂,h₃,hfit,hb⟩ := terminal (μ := a.R.μ)
    r.fine (same_period a.pair) (same_length a.pair) hp r.affordable
    (thin_half _ _ a.R.positive) H
  refine ⟨n,w,hn,hw,h₁,h₂,h₃,hfit,?_⟩
  change Budget (μ₀) a.B.X.F n (Network.Flow.Slot.scale a.pair.t.frame 0)
    (θ₀) a.R.μ a.B.X.m.a
  rw [same_price a.pair]
  exact hb _ _ le_rfl le_rfl

open Network Network.Flow

theorem Authority.station_protection :
    let A₀ := innerProtection L.A (L.a*a.previous)
    let F := a.pair.t.frame
    F.protect ≤ A₀ ∧ Fit {F with protect := A₀} ∧
      (μ₀).guard = 16*(A₀*F.period) ∧ (μ₀).radius = 24 ∧
      (μ₀).guard*2 ≤ (X₀).F.protect ∧ F.protect ≤ (X₀).F.protect := by
  intro A₀ F
  obtain ⟨hl,hf⟩ := Seed.Cap.Occupied.Quote.fitted a.pair L.protect
  have h₂ : (μ₀).guard*2 ≤ (X₀).F.protect := by rw [mul_comm]; exact r.protect
  refine ⟨hl,hf,r.fine.guard,r.fine.radius,h₂,?_⟩
  have hp : 0 ≤ A₀ := (by norm_num : (0:ℝ) ≤ 4096).trans (a.pair.t.result.valid.fit.protect.trans hl)
  refine hl.trans (le_trans ?_ h₂)
  rw [r.fine.guard]
  linarith only [hp,le_mul_of_one_le_right hp F.period_gt.le]

theorem Authority.station_guard :
    64*(μ₀).guard ≤ (X₀).F.protect ∧
      Fit {a.pair.t.frame with protect := 16*(μ₀).guard} := by
  have hg := zero_le_one.trans (μ₀).guard_pos
  have hh : 64*(μ₀).guard ≤ (X₀).F.protect :=
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) hg) a.pair.t.frame.period_gt.le).trans
      (r.guard.trans a.B.protect.symm).le
  have hfit := r.station_protection
  have hl : 4096 ≤ innerProtection L.A (L.a*a.previous) := hfit.2.1.protect
  have hm : 4096 ≤ (μ₀).guard := by
    rw [r.fine.guard]
    have hp : 0 ≤ innerProtection L.A (L.a*a.previous) :=
      (by norm_num : (0:ℝ) ≤ 4096).trans hl
    linarith only [hl,le_mul_of_one_le_right hp a.pair.t.frame.period_gt.le]
  exact ⟨hh,a.pair.fit.weaken (by linarith only [hm])
    ((mul_le_mul_of_nonneg_right (by norm_num : (16:ℝ) ≤ 64) hg).trans
      (hh.trans_eq a.B.protect))⟩

end MeasuredTrial.Paired

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
