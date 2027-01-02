module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Refined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Shift.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window

/-! Supply the entire enlarged ladder at a fixed logarithmic depth, without changing the original reading or the chosen formal expansion. -/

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

open Real (exp)
open Fold.Lag.Axis (scale observable)
open Fold.Lag.Band (Cut rung)

theorem Sheet.Report.Observation.rungs {c D : ℕ} (hc : 1 ≤ c) (hD : 1 ≤ D)
    (k₁ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ 1, ∀ᶠ s in g₀, ∀ x₁ : Modes x.v, ‖x₁‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      ∀ B ≥ K, ∀ i n, Cut t.T.frame B (c*Meet.depth w₀ D s) i n → ∀ q : Fin (n+1), ∀ z o, o ≤ k₁ →
      |observable t.T.book entries₀ s (Meet.depth w₀ D s)
        (scale t.T.frame (rung t.T.frame i n q) (c*Meet.depth w₀ D s)) z x₁ y o| ≤
          exp (ε*Meet.depth w₀ D s) := by
  have hl := a.live
  have h₀ := e.outer.flat_drift x.s.coordinates.experiment.drift_zero
    x.s.coordinates.experiment.drift_flat
  have hu := e.outer.uniform_speed a.C.axis.speed a.nested.short e.next a.uniform
    (fun i => (a.cost_pos i).le) rfl h₀
  have hw := a.C.axis.speed
  have hJ := e.reading.window.common
  have hh := Whitney.Read.depth_top hw hD
  have hv := Lag.cell_wide hw hJ e.reading.window.spatial e.reading.window.temporal le_rfl hh
    ((Contact.room hw hJ.nonneg hJ.room).interior D)
  have hreal := Lag.Panel.sensor_floors hν x.correct (inv_pos.mpr x.entry_pos) hw hJ e.sensors
  obtain ⟨hsec,hstart⟩ := e.forecast d
  have htime : ∀ᶠ s in g₀, (Meet.depth w₀ D s:ℝ) ≤ ((D+1:ℕ):ℝ)*Meet.window w₀ s := by
    simpa only [Nat.cast_add,Nat.cast_one] using hw.upper_depth D
  exact Relay.Trace.Shift.result (p := Potential.Exact.profile a.C) (F := t.T.frame) (b := t.T.book)
    d _ Tag.mark (fun _ _ => (Tag.abs_mark ..).le) e.reading.exact e.reading.response
    a.C.aligned x.s.coordinates.experiment hw hJ t.T.book_ends hc hv hreal
    a.nested.short a.nested.order hu (fun i => (Radial.Measured.positive a.cost_pos D₀ 1 i).le)
    hsec hstart (D+1) htime hh k₁ hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
