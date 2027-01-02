module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Refined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Levels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Speed

/-! Return the signed insertion measurements of this calibrated visit to the actual terminal column. The period projection and the two physical changes of basis are those of the given solution. -/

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

variable (d : Potential.Directions (Potential.Exact.profile a.C) x.s.setup.orthonormalBasis)
local notation "entries₀" => Lag.inserted d e.reading.R word₀ (Radial.Magnetic.Word.Seed.mark x.v)
local notation "K₀" => Lag.column x.s.setup.orthonormalBasis.toBasis t.T.result.solution entries₀

local notation "N₀" => Meet.Weight.actual w₀ a.J'

local notation "P₀" => lagCut w₀ a.J' (rawColumn w₀ a.J' K₀) 0

theorem Sheet.Report.Observation.phases
    (hproj : ∀ n, Reconcile.Projection.Column.Claim t.T.result.solution t.T.book entries₀ g₀ N₀ n) :
    Density.Phase.Signed g₀ w₀ t.T.book t.T.result.solution entries₀ e.reading.R P₀ := by
  have hl := a.live
  have hr := Lag.Panel.sensor_floors hν x.correct (inv_pos.mpr x.entry_pos) a.C.axis.speed
    e.reading.window.common e.sensors
  have hn := Radial.Measured.positive a.cost_pos D₀ 1
  have ht := e.outer.flat_drift x.s.coordinates.experiment.drift_zero
    x.s.coordinates.experiment.drift_flat
  have hu := e.outer.uniform_speed a.C.axis.speed a.nested.short e.next a.uniform
    (fun n => (a.cost_pos n).le) rfl ht
  exact Density.Phase.result d _ Tag.mark (fun i y => (Tag.abs_mark i y).le)
    e.reading.exact e.reading.response a.C.aligned x.s.coordinates.experiment
    a.C.axis.speed e.reading.window.common t.T.result.solution t.T.book_ends hr
    a.nested.short a.nested.order hu (fun i => (hn i).le)
    e.reading.window.spatial e.reading.window.temporal (e.refined d).1 hproj

theorem Sheet.Report.Observation.phase_levels
    (hproj : ∀ n, Reconcile.Projection.Column.Claim t.T.result.solution t.T.book entries₀ g₀ N₀ n)
    (n M : ℕ) : ∀ᶠ D in atTop, ∀ᶠ s in g₀,
      Density.Phase.Levels t.T.book t.T.result.solution entries₀ e.reading.R P₀
        t.T.result.data s (Meet.depth w₀ D s) n (w₀ s^M) :=
  (e.phases d hproj).levels a.C.axis.speed t.T.result.data n M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
