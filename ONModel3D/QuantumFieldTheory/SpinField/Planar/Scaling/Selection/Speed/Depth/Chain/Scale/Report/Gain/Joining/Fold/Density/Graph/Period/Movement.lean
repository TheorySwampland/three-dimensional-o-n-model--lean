module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Observed

/-! Read the bounded inserted column at zero lag and its next visit before imposing the arm equation. This is enough for the exterior cap measurements. -/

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

open Selection.Path Selection.Path.Series
open Selection.Path.Move

omit [Nonempty κ] in
theorem Sheet.Report.Observation.column_movement :
    BoundedCoeff g₀ ((U₀) 0) ∧ Translates g₀ w₀ D₀ ((U₀) 0) (fun s => (U₀) 0 (s+1)) := by
  have hl := a.live
  obtain ⟨hK,hg⟩ := e.refined d
  obtain ⟨_,_,hs,_⟩ := e.shift d hK
  have hw := a.C.axis.speed
  have hJ := a.nested.short
  have hd (s : ℕ) : ‖D₀ s‖ ≤ w₀ s :=
    le_add_of_nonneg_right (pow_nonneg (a.cost_pos s).le 1)
  have hb := hK.bound hw hJ
  have hv := Lag.Recenter.finite hw hJ e.next hK hg t.T.frame.long_pos
    (Eventually.of_forall hd) (e.common_values d)
  obtain ⟨V,hV,hb,_,ht,_⟩ := Lag.Ordinary.insertion hw t.T.frame.long_pos e.outer.bounded
    e.reading.bound (lagCut_finite w₀ a.J' (rawColumn w₀ a.J' K₀)) hb
    (Lag.Recenter.next hw hJ hb) hv hs
  rw [← hV.initial]
  exact ⟨bounded_linear (Flow.Seq.eval 0) hb,translate_read (Flow.Seq.eval 0) ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
