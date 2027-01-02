module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Reader.Earlier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Reader.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Punctured
import Mathlib.Tactic.Linarith

/-! Lift the preliminary price along the new stationary germ and apply the already fixed leg budget to its actual fields. -/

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

open Radial.Magnetic.Word.Restore

variable {T₁ η ρ α rate : ℝ} {N : ℕ}

include v in
theorem Motion.estimate_earlier (c : a₀.Column)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (r : z.Report) (b : x₀.SquareBudget T₁ η ρ) (hrate : 0 < rate)
    (hpaid : ∀ {ι : Type} [Fintype ι] (π : (ι → ℝ) → Modes j.next.v),
      AnalyticAt ℝ π 0 → π 0 = 0 →
      ∀ᶠ τ : ℝ in 𝓝[≠] 0, ∀ i : Direction (φ₀) π, ∀ {G T N₀},
        Reference.Realization x₀.v.K U₀ G T (r.Φ.field (π (τ • i.val))) N₀ →
        Chain.Scale.Report.Gain.Joining.Spectrum.Base (bits x₀.ρ) x₀.v.K N₀ →
        Product.Paid N₀ T₁ η ρ α ∧ ∃ C > (0:ℝ), Passage.Collar N₀ N rate C) :
    ∃ W : Modes j.next.v → Reader Λ, ∀ᶠ y in 𝓝[S₀] 0,
      Product.Markov (r.Φ.field y) ∧ Product.Squares (r.Φ.field y) (W y) (d₀ y) T₁ α b.cost ∧
        ∃ ℓ > (0:ℝ), 2/ℓ ≤ b.scale ∧ SiteData.Close (r.Φ.field y) (W y) (d₀ y)
          (Packet.probe Q x₀.c x₀.ψ) ℓ b.exponent b.remainder := by
  have : FiniteDimensional ℝ (Modes j.next.v) := fixedEigen_finite j.next.v.system j.next.v.orthogonal 3
  have hcenter : (0 : Modes j.next.v) ∈ S₀ := r.Φ.center
  have : (𝓝[S₀] 0).NeBot := nhdsWithin_neBot_of_mem hcenter
  obtain ⟨p,T,hcol,hbase⟩ := v.earlier c hs r
  let P := fun y => Product.Paid (p y) T₁ η ρ α ∧ ∃ C > (0:ℝ), Passage.Collar (p y) N rate C
  have he : ∀ᶠ y in 𝓝[S₀] 0, P y := by
    have ha : ∀ i, AnalyticAt ℝ (fun y => φ₀ y i) 0 := fun i =>
      (t.analytic i).comp_of_eq ((dc₀).analyticAt _) (map_zero _)
    refine Direction.lift ha r.Φ.center ?_
    intro ι hι π hπ hz
    refine Direction.of_punctured (P := P) ?_
    filter_upwards [hpaid π hπ hz,(Direction.near ha hπ hz
      (hcol.real.and hbase)).filter_mono nhdsWithin_le_nhds] with τ hp hh i
    exact hp i (hh i).1 (hh i).2
  exact b.charge hcol hrate (he.mono fun _ h => h.2) r.physical r.amplitude
    (he.mono fun _ h => h.1)

end Repeat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
