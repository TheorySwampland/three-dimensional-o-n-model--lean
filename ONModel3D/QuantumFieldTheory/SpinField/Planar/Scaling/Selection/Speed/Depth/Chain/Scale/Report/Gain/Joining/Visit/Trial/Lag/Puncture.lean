module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Priced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Strip.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Evidence

/-! On an actual observation, recover ordinary words and both insertion estimates from the same measured terminal annuli. -/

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

theorem Sheet.Report.Observation.puncture :
    (∃ C ≥ (1:ℝ), Lag.Puncture.Plain g₀ N₀ word₀ x.v.K Y₀ mark₀
      t.T.frame t.T.book P₀ p₀.α C) ∧
    ∃ C ≥ (1:ℝ), Lag.Puncture.Matching g₀ word₀ x.v.K p₀.G mark₀ t.T.frame t.T.book p₀.α
      hb₀ N₀ P₀ (layers Z₀) C := by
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
  have hv := x.witness.guarded hr a.C.positive a.C.axis.speed
    a.nested.wide.common a.C.order a.accepted
  have hstrip := e.reading.terminal_strip x.errors.calibration x.errors.collar hv
    le_rfl a.nested.order
  rw [x.witness.action] at hs hsource
  have hd := (congrArg (fun u => Exchange.Inputs g₀ N₀ x.v.K u (layers Z₀) word₀)
    x.witness.action).mp hd

  exact Lag.Puncture.available x.v.interior x.correct (inv_pos.mpr x.entry_pos)
    hm hs hg hd (zero_le_one.trans hM) hsource he hend hstrip

theorem Sheet.Report.Observation.plain :
    ∃ C ≥ (1:ℝ), Lag.Puncture.Plain g₀ N₀ word₀ x.v.K Y₀ mark₀
      t.T.frame t.T.book P₀ p₀.α C := e.puncture.1

variable (d : Potential.Directions (Potential.Exact.profile a.C) x.s.setup.orthonormalBasis)
local notation "V₀" => (fun s j => Lag.charge d e.reading.R s j)

set_option maxHeartbeats 7400000 in
theorem Sheet.Report.Observation.insertions :
    Lag.Puncture.Prepared g₀ w₀ word₀ V₀ x.v.K p₀.G mark₀ t.T.frame t.T.book p₀.α hb₀ ∧
    Lag.Puncture.Released g₀ w₀ word₀ V₀ x.v.K p₀.G mark₀ t.T.frame t.T.book p₀.α := by
  obtain ⟨C,hC,hm⟩ := e.puncture.2
  have hw₁ := a.C.axis.speed
  have hr := Contact.room hw₁ a.nested.short.nonneg a.nested.short.room
  exact Lag.Puncture.Matching.window (A := A × Tag.Bits) (X := Modes x.v)
    (l := g₀) (w := w₀) (P := P₀) (N := N₀) (U := word₀)
    (K := x.v.K) (q := layers Z₀) (g := p₀.G) (mark := mark₀)
    (F := t.T.frame) (b := t.T.book) (α := p₀.α) (hbase := hb₀) (C₀ := C)
    V₀ hw₁ hr (fun _ _ => a.C.hh _) (fun k => charged e.reading d k) hC hm

theorem Sheet.Report.Observation.prepared :
    Lag.Puncture.Prepared g₀ w₀ word₀ V₀ x.v.K p₀.G mark₀ t.T.frame t.T.book p₀.α hb₀ :=
  (e.insertions d).1

theorem Sheet.Report.Observation.released :
    Lag.Puncture.Released g₀ w₀ word₀ V₀ x.v.K p₀.G mark₀ t.T.frame t.T.book p₀.α :=
  (e.insertions d).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
