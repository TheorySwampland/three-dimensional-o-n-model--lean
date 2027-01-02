module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Puncture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Finite.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! Use the observed calibration for the extra old gates in a transferred graph. -/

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

open Chain.Scale.Report (layers)
open scoped Chain.Scale.Nearby

local notation "N₀" => Meet.Weight.actual w₀ a.J'
local notation "P₀" => Meet.Weight.threshold w₀ a.J'
local notation "Y₀" => fun j => Radial.Magnetic.Word.Survey.shell m₀ p₀.G
  (Radial.Magnetic.Word.Survey.thickness 4 j)
local notation "mark₀" => Radial.Magnetic.Word.Seed.mark x.v
local notation "hb₀" => Exchange.Inputs.baseline (a.inputs e.reading)

theorem Sheet.Report.Observation.finite_legs :
    Lag.Puncture.Middle.Finite.Window g₀ N₀ word₀ x.v.K p₀.G mark₀ hb₀ := by
  have hl := a.live
  have hd := a.inputs e.reading
  have hv := x.witness.guarded x.evidence.1.joint.rule a.C.positive a.C.axis.speed
    a.nested.wide.common a.C.order a.accepted
  have hstrip := e.reading.terminal_strip x.errors.calibration x.errors.collar hv
    le_rfl a.nested.order
  exact Lag.Puncture.Middle.Finite.result hstrip hd.production.broad hd.baseline p₀.G mark₀

theorem Sheet.Report.Observation.finite_legs_with :
    Lag.Puncture.Middle.Finite.Window_with g₀ N₀ word₀ x.v.K p₀.G mark₀ hb₀ := by
  have hl := a.live
  have hd := a.inputs e.reading
  have hv := x.witness.guarded x.evidence.1.joint.rule a.C.positive a.C.axis.speed
    a.nested.wide.common a.C.order a.accepted
  have hstrip := e.reading.terminal_strip x.errors.calibration x.errors.collar hv
    le_rfl a.nested.order
  exact Lag.Puncture.Middle.Finite.result_with hstrip hd.production.broad hd.baseline p₀.G mark₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
