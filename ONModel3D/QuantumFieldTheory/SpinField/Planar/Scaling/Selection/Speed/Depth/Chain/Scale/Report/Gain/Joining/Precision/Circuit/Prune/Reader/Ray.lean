module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Axis.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Reader.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Field.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.FieldTest
import Mathlib.Tactic.Linarith

/-! Recover the previous calibrated reader on arbitrary measured rays through the same stationary fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired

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
open Calibration.Parent.Seed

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

variable {a : Paired x q M}

open Network
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Chain.Scale.Report.Gain

local notation "physicalReader" => rebase Q x.c (reader x.h x.ψ x.ξ)

set_option maxHeartbeats 3400000 in
theorem realized_on (c : a.Column)
    {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (curve : B → Network.Table.Map a.B.X.F.Tone) (direction : V → B)
    (hdir : ∀ v, ‖direction v‖ ≤ 1)
    (h₀ : curve 0 = a.R.supply.base) (ha : AnalyticAt ℝ curve 0) :
    ∀ᶠ τ : ℝ in 𝓝 0, ∀ i : V, ∀ {y μ k' d}
      (_ : Orbit.Measured a.B.t a.R.supply a.R.gap a.R.k (curve (τ • direction i)) y μ k' d)
      {G : Reference.Source}, Reference.Generates G μ → Critical.Interaction.UnitTwoPoint k' d →
      Spherical.SignedLaw μ → ∃ N T, Reference.Realization x.v.K physicalReader G T μ N ∧
        Chain.Scale.Report.Gain.Joining.Spectrum.Base (bits x.ρ) x.v.K N := by
  have hd : 3 ≤ a.B.d := by linarith only [a.B.height, Nat.cast_nonneg (α := ℝ) M]
  have hk : Compatible (bits x.ρ) x.v.K := by
    rw [x.witness.channel]
    exact Experiment.Price.compatible x.evidence
  have hclear : 1 < c.S.clearance := by rw [c.clearance_eq]; exact a.R.large
  have hf := Precision.Visit.lifted_realization a.R.supply a.R.less.le a.R.small c.S x.ρ sp₀
    a.R.gap hd x.gap a.R.loss c.op_eq c.mark_eq c.width_eq x.v.interior c.realized hk
    hclear x.cell.covariant a.R.analytic a.R.base a.R.certified c.attracts
  have hb : Tendsto curve (𝓝 0) (𝓝 a.R.supply.base) := by
    rw [← h₀]
    exact ha.continuousAt.tendsto
  filter_upwards [Axis.carry hdir (hb.eventually hf)] with τ he i y μ k' d w G hg hu hs
  obtain ⟨N,T,hreal⟩ := he i w.token.stamp w.observed w.preserved w.token.kernel
    (Flow.Grade.Raw.symmetric w.token.exchangeable) hu w.token.conformal hg hs w.data.moments
  have hc := Spherical.covariance hg w.data.moments w.token.conformal
  have hturn : Turns (bits x.ρ) physicalReader := x.cell.covariant
  have hsym := Chain.Scale.Report.Gain.Joining.symmetric hreal c.respects
    (hturn.symmetric (hs.transform_ae hc))
  exact ⟨N,T,hreal,hreal.letter.shift,Meet.Reading.Reverse.positive hreal.letter.fixed,
    hsym,x.v.interior,c.respects,hreal.letter.fixed⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
