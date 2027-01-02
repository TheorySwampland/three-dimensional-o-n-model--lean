module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Readings
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Refinement.Moving

/-! Use the inner width of the actual observation for both gauge samples. The growth witness, real line and moving coefficients come from its single reading. -/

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

open Asymptotics
open Fold
attribute [local instance] Chain.Scale.Cap.Physical.Template.book_finite

variable [FiniteDimensional ℝ (Modes x.v)] {p₀ : t.Price} (e : q.Observation p₀)

local notation "word₀" => a.C.words a.J e.reading.R

open Reconcile
local notation "p₁" => Profile.sample (Radial.Magnetic.Word.Survey.sample x.v p₀.G 4) word₀
local notation "T₀" => Flow.Slot.table t.T.result
local notation "mark₀" => Radial.Magnetic.Word.Seed.mark x.v

open Density.Graph

set_option maxHeartbeats 6800000 in
theorem Sheet.Report.Observation.gauge_readings :
    Ratio.Readings g₀ w₀ mark₀ word₀ T₀ e.β e.reading.R e.inner.raw (width m₀) := by
  have hl := a.live
  have ht := e.outer.flat_drift x.s.coordinates.experiment.drift_zero
    x.s.coordinates.experiment.drift_flat
  have hu := e.outer.uniform_speed a.C.axis.speed a.nested.short e.next a.uniform
    (fun i => (a.cost_pos i).le) rfl ht
  have hm := p₀.geometry 1 le_rfl
  have he : p₀.α ≤ t.T.frame.protect :=
    hm.margin.small.trans ((by norm_num : (1:ℝ)/4 ≤ 32).trans hm.protect)
  refine Ratio.readings (F := t.T.frame) (b := t.T.book) (V := p₁) (ε := p₀.α)
    (mark := mark₀) (U := word₀) (r := m₀) (R := e.reading.R) (u := e.β)
    (p := e.inner.raw) (J := a.J') (w := w₀) (l := g₀) t.T.result.valid.fit
    (t.T.placement (1/3) le_rfl).lattice hm.width_eq he a.C.axis.speed a.nested.short hu
    (fun i => (Radial.Measured.positive a.cost_pos D₀ 1 i).le) e.reading.response.growth
    e.reading.response.zero (fun o => (e.real_line o).mono fun _ h => h.2) ?_ ?_ T₀
  · obtain ⟨_,hC,hp₀⟩ := e.plain
    exact fun o => Substitution.control hC hp₀ (e.shift_large o 2)
  exact Refinement.moving e.stage (Coupling.graph_room a.C.axis.speed a.nested.short)
    e.inner.matched e.inner.records

theorem Sheet.Report.Observation.calibrated :
    Ratio.Calibrated g₀ w₀ mark₀ word₀ T₀ e.β e.reading.R e.inner.raw := by
  have h := t.T.result.valid
  exact Ratio.calibration (F := t.T.frame) (o := T₀) (u := e.β) (p := e.inner.raw)
    (R := e.reading.R) (J := a.J') (w := w₀) (l := g₀)
    t.T.result.solution.steady h.fit (t.T.placement (1/3) le_rfl).lattice
    a.C.axis.speed a.nested.short e.reading.response.growth e.coherent.bounded e.coherent.limit
    (Ratio.reference_ne h.fit h.sound h.geometry.pair) e.gauge_readings

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
