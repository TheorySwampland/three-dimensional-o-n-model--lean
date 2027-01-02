module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Speed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Secant

/-! The same physical observation controls the right projection of the
measured arms throughout every retained depth window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record

open Critical Filter MeasureTheory NonGaussian
open Equator.Law (dimension)
open Network
open Network.Flow (Spectrum Wide)
open Network.Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri)
open Chain.Scale.Cap.Physical (Layout Modes)
open Radial.Magnetic.Word
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}

open Chain.Scale.Cap.Physical (CutWidths)

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable [FiniteDimensional ℝ (low Q (dimension p Q) 3)]
    {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {a : x.Session} {t : a.Record} {z : t.Sheet} {q : z.Report}

local notation "Δ₀" => dimension p Q
local notation "m₀" => tri (L.a*k)
local notation "s₀" => Real.log (width 1)
local notation "ℓ₀" => Real.log (width m₀)
local notation "g₀" => Chain.axis ν S p Q m₀ 1
local notation "Z₀" => Lookup.letters hν S x.h x.ψ x.ξ x.g m₀ ((width m₀:ℝ)^Δ₀) x.t x.D 1
local notation "D₀" => Selection.Layer.displacement x.s.coordinates.detector (Chain.Scale.Report.layers Z₀)
local notation "w₀" => Radial.Measured.cost D₀ (Speed.cost a.G a.β s₀ ℓ₀) 1

open Fold
attribute [local instance] Chain.Scale.Cap.Physical.Template.book_finite

variable [FiniteDimensional ℝ (Modes x.v)] {p₀ : t.Price} (e : q.Observation p₀)

local notation "word₀" => a.C.words a.J e.reading.R

open Reconcile
local notation "N₀" => Meet.Weight.actual w₀ a.J'
local notation "p₁" => Profile.sample (Radial.Magnetic.Word.Survey.sample x.v p₀.G 4) word₀
local notation "B₀" => t.T.result.solution

theorem Sheet.Report.Observation.projected_bound
    (hc : Cubic.View g₀ t.T.frame t.T.book (Meet.Weight.threshold w₀ a.J') N₀ p₁)
    (n b M : ℕ) :
    ∀ᶠ s in g₀, ∀ l < 2 * Meet.depth w₀ b s, ∀ i ≤ n, ∀ v : Modes x.v, ‖v‖ ≤ 1 →
      ∀ α c, |(∑ j, jetValue (Lag.Clock.arm B₀ ω.outer l α j ∘
          Lag.Clock.sample e.reading.R e.outer.raw s n) i v * (B₀).fold (j,c)) -
        ∑ j, (B₀).fold (α,j) * jetValue (timed B₀ ω.outer l j c ∘
          Lag.Clock.sample e.reading.R e.outer.raw s n) i v| ≤ w₀ s^M := by
  have ht := e.outer.flat_drift x.s.coordinates.experiment.drift_zero
    x.s.coordinates.experiment.drift_flat
  have hu := e.outer.uniform_speed a.C.axis.speed a.nested.short e.next a.uniform
    (fun i => (a.cost_pos i).le) rfl ht
  have ho := (e.outer.view.finite.first x.s.coordinates.experiment.drift_zero
    x.s.coordinates.experiment.drift_flat e.analytic 0).1
  rw [e.base] at ho
  have hr := Projection.observed e.outer a.C.axis.speed a.nested.short
    (p₀.rate.factor.trans p₀.cost) e.stage hc
  exact Projection.result (b := t.T.book) (c := L.c) (d := t.d) (R := e.reading.R)
    B₀ ω.outer (Spectrum.measured hν hS hp hw hQ) E q₀ t.T.result.fold t.T.result.spread
    t.T.book_ends rfl rfl t.T.result.valid.paid t.T.result.valid.fit (t.T.placement (1/3) le_rfl)
    a.C.axis.speed a.nested.short e.next hu (fun i => (Radial.Measured.positive a.cost_pos D₀ 1 i).le)
    e.reading.response.growth e.reading.response.zero e.outer.view.bounded ho hr n b M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
