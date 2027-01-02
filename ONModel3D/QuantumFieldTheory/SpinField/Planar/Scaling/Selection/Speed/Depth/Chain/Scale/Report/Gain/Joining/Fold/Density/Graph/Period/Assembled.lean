module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Attained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Measured

/-! Use the actual arm estimate to recover the analytic period, its drift derivative and the two signed arrays on the measured column. -/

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

open Meet (BoundedCoeff productTerm)

local notation "n₀" => Meet.Weight.actual w₀ a.J'
variable (d : Potential.Directions (Potential.Exact.profile a.C) x.s.setup.orthonormalBasis)
local notation "K₀" => Lag.column x.s.setup.orthonormalBasis.toBasis t.T.result.solution
  (Lag.inserted d e.reading.R word₀ (Radial.Magnetic.Word.Seed.mark x.v))
local notation "U₀" => lagCut w₀ a.J' (rawColumn w₀ a.J' K₀)

omit [Nonempty κ] in
theorem Sheet.Report.Observation.period_measured
    (hperiod : 8 < t.T.frame.period)
    (he : ∀ n M : ℕ, ∀ᶠ b in atTop, ∃ A₀ ≥ (0:ℝ), ∀ᶠ s in g₀,
      ∀ (u y : Modes x.v) (i : ι),
        |rawColumn w₀ a.J' K₀ 0 s n (fun _ => u) y i -
          Lag.Clock.actualArms t.T.result.solution ω.outer e.reading.R e.outer.raw
            (rawColumn w₀ a.J' K₀) (Meet.depth w₀ b) s n u y i| ≤
          A₀ * ‖w₀ s ^ M * ‖u‖ ^ n‖ * ‖y‖) :
    Density.Graph.Period.Attained t.T.result.data ω.outer g₀ w₀ a.J' e.reading.R
      D₀ drift₀ e.outer.raw ((U₀) 0) := by
  have hl := a.live
  obtain ⟨hK,hg⟩ := e.refined d
  have hr := e.common_values d
  obtain ⟨axis,hL,hs,_⟩ := e.shift d hK
  have hc := Whitney.cylinders e.reading e.next
  obtain ⟨htr,htp⟩ := e.moved hc (e.graphs hc)
  obtain ⟨m,hm⟩ := (t.T.result.solution.equationAt ω.outer).period_analytic
  obtain ⟨f,hf⟩ := Flow.Joint.Change.solution_analytic t.T.result.solution ω.outer
  obtain ⟨_,hU,htU,hconj,hP,hM,hJac,hZ⟩ := Density.Graph.Period.measured
    (B := t.T.result.solution) («w₀» := Speed.cost a.G a.β s₀ ℓ₀)
    (R := e.reading.R) (axis := axis) (K := K₀) e.outer t.T.result.data
    a.C.axis.speed a.nested.short inf_le_left a.uniform (fun i => (a.cost_pos i).le)
    rfl e.next e.reading.response.growth e.reading.response.zero e.follows e.forward e.base
    x.s.coordinates.experiment.drift_zero x.s.coordinates.experiment.drift_flat e.analytic
    htr htp t.T.result.valid.paid t.T.result.valid.fit hperiod hK hg hr hs
    (by intro Y _ _ P b; exact (e.motion b).shift P) he hL hm hf
  exact ⟨m,f,hm,hf,hU,htU,hconj,hP,hM,hJac,hZ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
