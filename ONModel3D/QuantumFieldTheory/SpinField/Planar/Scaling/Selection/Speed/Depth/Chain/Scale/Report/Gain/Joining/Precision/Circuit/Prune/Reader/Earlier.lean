module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Reader.Previous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Reader.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Pair
import Mathlib.Tactic.Linarith

/-! Run the earlier fixed channel on the completed later sheet and choose its real letter law on the full analytic locus. -/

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


namespace Repeat

variable [Nonempty κ] {j : Repeat x₀ k} {a₀ : Paired x₀ q M}
    {s : j.next.Session} {t : s.Record} {z : t.Sheet}
    (v : Motion j a₀ z) {ι' : Type} [Fintype ι']

local notation "dc₀" => j.next.s.setup.orthonormalBasis.toBasis.equivFunL.toContinuousLinearMap
local notation "φ₀" => fun y : Modes j.next.v => fun i => t.b i (dc₀ y)

open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen_finite)
open Packet.Signed.Restart (Columns)
open Experiment (Direction)

local notation "Λ" => (A × Tag.Bits)
local notation "S₀" => Set.ofPred (fun y : Modes j.next.v => φ₀ y = 0)
local notation "U₀" => rebase Q x₀.c (reader x₀.h x₀.ψ x₀.ξ)
local notation "K₀" => fun y : Modes j.next.v => z.V.kernel (dc₀ y)
local notation "G₀" => fun y : Modes j.next.v => Reference.line (Spherical.Moment.generate (K₀ y))
local notation "d₀" => z.V.exponent ∘ dc₀
local notation "J₀" => a₀.B.J.atWidth a₀.B.t.result.solution.steady a₀.R.μ
    (a₀.R.less.le.trans a₀.R.small)

include v in
theorem Motion.earlier (c : a₀.Column)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound) (r : z.Report) :
    ∃ N T, Columns (𝓝[S₀] 0) Q Δ₀ x₀.v U₀ r.Φ.field d₀ N G₀ T ∧
      ∀ᶠ y in 𝓝[S₀] 0, Chain.Scale.Report.Gain.Joining.Spectrum.Base (bits x₀.ρ) x₀.v.K (N y) := by
  refine Packet.Signed.Restart.Columns.previous r.columns ?_
  have : FiniteDimensional ℝ (Modes j.next.v) := fixedEigen_finite j.next.v.system j.next.v.orthogonal 3
  have ha : ∀ i, AnalyticAt ℝ (fun y => φ₀ y i) 0 := fun i =>
    (t.analytic i).comp_of_eq ((dc₀).analyticAt _) (map_zero _)
  refine Direction.lift ha r.Φ.center ?_
  intro ι hι π hπ hz
  let curve := a₀.B.J.move ∘ (v.f ∘ ((dc₀) ∘ π))
  have h₀ : curve 0 = a₀.R.supply.base := by
    change a₀.B.J.move (v.f ((dc₀) (π 0))) = _
    rw [hz,map_zero]
    exact (congrArg a₀.B.J.move v.base).trans (J₀).initial
  have hreg : AnalyticAt ℝ curve 0 := (a₀.B.J.move.analyticAt _).comp
    (v.analytic.comp_of_eq (((dc₀).analyticAt _).comp hπ) (by change (dc₀) (π 0) = 0; rw [hz,map_zero]))
  have haux := Paired.realized_on c curve (fun i : Direction φ₀ π => i.val)
    (fun i => i.property.1) h₀ hreg
  have hr := r.columns.real.and (r.columns.signed.and (r.physical.and r.amplitude))
  filter_upwards [haux,v.along hs r π hπ hz,Direction.near (φ := φ₀) ha hπ hz hr]
    with τ haux hm hr i
  obtain ⟨w⟩ := hm i
  obtain ⟨hreal,ho,hp,ham⟩ := hr i
  have hunit := Spherical.Projection.Coupling.Tower.twoPoint hp ho ham
  exact haux i w hreal.magnetic hunit ho

end Repeat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
