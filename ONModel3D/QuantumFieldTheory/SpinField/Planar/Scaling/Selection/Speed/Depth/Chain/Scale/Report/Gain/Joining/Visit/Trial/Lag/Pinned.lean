module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Pinned.Actual
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! At the actual observation any bounded set of old contact points can be restored after the center has been fixed. -/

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

set_option maxHeartbeats 7000000 in
theorem Sheet.Report.Observation.recovery_with :
    Lag.Puncture.Middle.Recovery_with g₀ w₀ word₀ x.v.K p₀.G mark₀ t.T.frame t.T.book
      p₀.α hb₀ := by
  have hl := a.live
  have hr := x.evidence.1.joint.rule
  have hd := a.inputs e.reading
  obtain ⟨_,_,_,_,hg,_⟩ := id x.correct
  have hm := p₀.geometry 1 le_rfl
  have hspan : 2 ≤ L.R.val*L.A := by
    rw [← t.T.protect]
    exact (by norm_num : (2:ℝ) ≤ 64).trans hm.room
  obtain ⟨_,_,_,hM,hsource,he,_,_,_,_,_,_,hend,_⟩ :=
    Exchange.priced t.T hr x.witness x.entry_pos x.adapted x.invariant x.correct
      (Target.setup hν Current.bounded_twist).choose_spec.2 x.errors.target a.C.axis.speed
      a.nested.short a.accepted t.wall hspan hp a.power a.envelope a.bound hg hm hd
  have hs : Exchange.Sensors ν x.ψ x.e x.ξ (min x.τ (x.δ/2)) x.v.interior
      x.v.U.letter (layers Z₀) g₀ N₀ := by
    intro L₀
    filter_upwards [e.sensors L₀,a.nested.order] with s h₁ h₂ j hj
    exact h₁ j (hj.trans_le h₂)
  rw [x.witness.action] at hs hsource
  have hd := (congrArg (fun u => Exchange.Inputs g₀ N₀ x.v.K u (layers Z₀) word₀)
    x.witness.action).mp hd

  have hw₁ := a.C.axis.speed
  have hroom := Contact.room hw₁ a.nested.short.nonneg a.nested.short.room
  exact Lag.Puncture.Middle.Pinned.actual x.v.interior x.correct (inv_pos.mpr x.entry_pos)
    hm hs hg hd (zero_le_one.trans hM) hsource he hend hw₁ hroom e.finite_legs e.recovery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
