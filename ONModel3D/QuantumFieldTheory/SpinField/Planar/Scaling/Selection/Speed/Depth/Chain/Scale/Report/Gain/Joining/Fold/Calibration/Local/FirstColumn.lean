module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Local.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Tariff

/-! Choose the first test and the two physical tariffs before a second field or record is specified. -/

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

set_option maxHeartbeats 2200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 250000
open Network
open Precision.Seed.Bare.Rooted (FieldPrint FieldChart)
open Calibration.Parent.Seed
open Chain.Scale.Cap.Physical (Modes)
open Network.Flow.Slot (Mass scale)
open Letter.Period.Magnetic.Report (Step)
open Meet.Terminal (rule)
open Precision.Seed.Bare.Rooted (Prepared Priced)
open UniqueCFT.Report (Law)
open Acceleration
open Chain.Scale.Report.Gain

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

local notation "m₀" => tri (L.a*k)
local notation "Λ" => (A × Tag.Bits)
local notation "X₀" => a.R.supply
local notation "F₀" => a.R.supply.atWidth a.R.θ a.R.small
local notation "op₀" => Calibration.High.Supply.replacement (F₀) a.R.gap sp₀ a.R.k
local notation "π₀" => Letter.Period.Magnetic.Initial.Orbit.project (bits x.ρ)
local notation "r₂" => Subtype.val (scale a.B.X.F a.R.ℓ)
local notation "Y₀" => π₀ (a.R.Y Δ₀)
local notation "Z₀" => Letter.Period.Magnetic.Recovery.Local.Start.initial (Calibration.High.Supply.h F₀) a.B.X.c a.R.a₀ Δ₀
local notation "A₀" => (‖a.R.supply.m.lift a.Z.n‖ + 1)
local notation "R₀" => (((Stress.Fixed.Construction.Mesh.Root.Block.width m₀:ℝ)^M)⁻¹)
local notation "K₃" => ((Fintype.card Λ:ℝ) * (a.Z.T+1))
local notation "J₀" => a.B.J.atWidth a.B.t.result.solution.steady a.R.μ (a.R.less.le.trans a.R.small)

open Shield.Frontier.Letter

theorem first_selection (c₀ : Column a) (θ : Wide) {c₁ c α : ℝ} (hc₁ : 0 < c₁)
    (hc : 0 < c) (hα : 0 < α) (hα' : α ≤ 1) (C₂ : ℝ) (K₀ : ℕ) :
    Nonempty {B : x.FirstBudget a.R.H (Pairing.exponent a.B.X.F a.R.μ c₁) c c₀.fee C₂ α K₀ θ //
      B.Reserved a.R.v a.R.μ.val (Flow.gapRate a.B.X.F.ratio.val) K₃} := by
  have hχ := Activation.Record.exponent_range a.B.X.F a.R.positive hc₁
  exact x.firstBudget ⟨hχ.1,hχ.2.le⟩ hc hα hα' a.R.H c₀.fee C₂ K₀ θ
    a.R.v a.R.μ.val (Flow.gapRate a.B.X.F.ratio.val) K₃

theorem first_tariff (c₀ : Column a) (θ : Wide) {c₁ c α : ℝ} (hc₁ : 0 < c₁)
    (hc : 0 < c) (hα : 0 < α) (hα' : α ≤ 1) (C₂ : ℝ) (K₀ : ℕ) (pad : Λ) :
    ∃ B : x.FirstBudget a.R.H (Pairing.exponent a.B.X.F a.R.μ c₁) c c₀.fee C₂ α K₀ θ,
      B.Reserved a.R.v a.R.μ.val (Flow.gapRate a.B.X.F.ratio.val) K₃ ∧
      ∀ᶠ q₁ in atTop, ∀ᶠ q₂ in atTop, Nonempty (Tariff c₀ pad B.k₁ q₁ q₂) := by
  obtain ⟨B⟩ := first_selection c₀ θ hc₁ hc hα hα' C₂ K₀
  exact ⟨B.val,B.property,c₀.tariff pad B.val.k₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
