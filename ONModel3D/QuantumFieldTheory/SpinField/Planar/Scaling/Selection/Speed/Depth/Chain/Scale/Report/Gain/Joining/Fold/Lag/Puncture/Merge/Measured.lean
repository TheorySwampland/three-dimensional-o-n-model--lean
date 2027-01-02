module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Priced
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! Restrict the observed sensor to the comparison window of the same record. Its measured legs and common source then supply both exterior tests. -/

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

omit [Nonempty κ] in
theorem Sheet.Report.Observation.paired :
    ∃ H ≥ (3:ℝ), ∃ B ≥ (1:ℝ),
      Density.Paired.Ready g₀ w₀ x.v.interior (Radial.Magnetic.Word.Seed.mark x.v)
        (a.inputs e.reading).baseline t.T.frame t.T.book p₀.G p₀.α H B := by
  have hl := a.live
  have hr := x.evidence.1.joint.rule
  have hd := a.inputs e.reading
  obtain ⟨_,_,_,_,hg,_⟩ := id x.correct
  have hm := p₀.geometry 1 le_rfl
  have hspan : 2 ≤ L.R.val*L.A := by
    rw [← t.T.protect]
    exact (by norm_num : (2:ℝ) ≤ 64).trans hm.room
  obtain ⟨_,_,_,_,_,he,_,_,_,_,_,_,hend,_⟩ :=
    Exchange.priced t.T hr x.witness x.entry_pos x.adapted x.invariant x.correct
      (Target.setup hν Current.bounded_twist).choose_spec.2 x.errors.target a.C.axis.speed
      a.nested.short a.accepted t.wall hspan hp a.power a.envelope a.bound hg hm hd
  have hs : Exchange.Sensors ν x.ψ x.e x.ξ (min x.τ (x.δ/2)) x.v.interior
      x.v.U.letter (Chain.Scale.Report.layers Z₀) g₀ (Meet.Weight.actual w₀ a.J') := by
    intro u
    filter_upwards [e.sensors u,a.nested.order] with s h₁ h₂ j hj
    exact h₁ j (hj.trans_le h₂)
  have hmark := x.marked
  rw [x.witness.action] at hs hmark
  have hd' := (congrArg (fun γ => Exchange.Inputs g₀ (Meet.Weight.actual w₀ a.J') x.v.K
    γ (Chain.Scale.Report.layers Z₀) word₀) x.witness.action).mp hd
  exact Density.Paired.result hν a.C.axis.speed
    (Contact.room a.C.axis.speed a.nested.short.nonneg a.nested.short.room)
    x.v.interior x.correct (inv_pos.mpr x.entry_pos) hm hs hg hd' hmark he hend

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
