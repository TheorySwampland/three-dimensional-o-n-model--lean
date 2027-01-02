module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Closing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Forward
import Mathlib.Tactic.NormNum

/-! Transport the observed drift and the two table widths along one trajectory. Restrict each positive step to the same short window as the negative steps. -/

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
variable [Nonempty κ]

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}

set_option maxHeartbeats 6200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 450000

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
open Selection.Path.Move (Translates)
attribute [local instance] Chain.Scale.Cap.Physical.Template.book_finite

variable [FiniteDimensional ℝ (Modes x.v)] {p₀ : t.Price} (e : q.Observation p₀)

local notation "word₀" => a.C.words a.J e.reading.R
local notation "reading₀" => Short.read t.T.book.unit t.T.book.base
  t.T.book.left t.T.book.right (Profile.sample (Radial.Magnetic.Word.Survey.sample x.v p₀.G 4) word₀)

local notation "drift₀" => Meet.Posterior.Base.drift (a.C.base a.J)
  (Meet.Detection.Cylinders.operator (Meet.Reading.Tests.cylinders
    (Radial.Magnetic.Actual.Test.tests (A × Tag.Bits))) x.s.coordinates.detector) e.reading.R

open Density.Graph

omit [Nonempty κ] in
theorem Sheet.Report.Observation.forward :
    Density.Graph.Period.Forward g₀ w₀ a.J' e.reading.R drift₀ := by
  have he := Density.Graph.Period.forward a.C.aligned a.C.axis.speed a.nested.wide.common
    e.reading.exact e.reading.response
  intro n
  filter_upwards [he n,a.nested.order] with s hs hJ i hi
  exact hs i (hi.trans hJ)

omit [Nonempty κ] in
theorem Sheet.Report.Observation.motion :
    ∀ b, Lag.Clock.Motion g₀ w₀ a.J' b e.reading.R D₀ drift₀ := by
  have hl := a.live
  have h₁ := e.outer.flat_drift x.s.coordinates.experiment.drift_zero
    x.s.coordinates.experiment.drift_flat
  have h₄ := e.outer.uniform_speed a.C.axis.speed a.nested.short e.next a.uniform
    (fun i => (a.cost_pos i).le) rfl h₁
  have hc := Whitney.cylinders e.reading e.next
  have ht := Whitney.moved_drift e.reading hc
  intro b
  refine ⟨a.C.axis.speed,a.nested.short,inf_le_left,h₄,
    fun i => (Radial.Measured.positive a.cost_pos D₀ 1 i).le,e.next,e.reading.response.growth,
    e.reading.response.zero,e.follows,e.reading.bound,e.outer.bounded,e.outer.shift,h₁,ht,?_⟩
  intro Y _ _ P
  exact Lag.Panel.turn e.reading le_rfl a.nested.short a.nested.order e.next P b

omit [Nonempty κ] in
theorem Sheet.Report.Observation.inner_translates :
    Translates g₀ w₀ D₀ e.inner.raw (fun s => e.inner.raw (s+1)) := by
  have hl := a.live
  have h := p₀.geometry 1 le_rfl
  have hA : 1 < t.T.frame.protect := (by norm_num : (1:ℝ) < 32).trans_le h.protect
  have hB := h.large.trans_eq h.ratio.symm
  have hg := e.graphs (Whitney.cylinders e.reading e.next)
  exact hg.recenter e.inner a.C.axis.speed e.reading.bound e.next a.nested.short hA hB
    (lt_of_le_of_lt ω.inner.nonneg e.lower) p₀.cost p₀.price.le e.stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
