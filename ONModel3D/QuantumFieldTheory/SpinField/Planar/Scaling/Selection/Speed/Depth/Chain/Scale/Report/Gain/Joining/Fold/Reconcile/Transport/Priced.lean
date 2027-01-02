module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Transport.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Result
import Mathlib.Tactic.Linarith

/-! Choose the base of the subword estimate once before the order of its moment. The original word and the additional shifted word both qualify. -/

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

open Recovery.Layer.Band.Tree (combine)
open Chain.Scale.Report (layers)
local notation "N₀" => Meet.Weight.actual w₀ a.J'
local notation "mark₀" => Radial.Magnetic.Word.Seed.mark x.v


open Reconcile
local notation "p₁" => Profile.sample (Radial.Magnetic.Word.Survey.sample x.v p₀.G 4) word₀
local notation "P₀" => Meet.Weight.threshold w₀ a.J'

theorem Sheet.Report.Observation.timed_priced (o : ℕ) :
    ∃ B ≥ (1:ℝ), ∀ r ≥ 1, ∀ ε > (0:ℝ), ∃ d : ℕ, ∀ᶠ s in g₀,
    ∀ j ∈ Finset.Icc d (N₀ s), ∀ w, Expense.Record x.v.K p₀.G j w →
      Fold.Density.Graph.Measure.Priced
        (Radial.Magnetic.Word.Survey.panel x.v.K (TreeJet.Entry.thin m₀ p₀.G j) mark₀ w)
          word₀ s j o r B ε := by
  have hs : Exchange.Sensors ν x.ψ x.e x.ξ (min x.τ (x.δ/2)) x.v.interior
      x.v.U.letter (layers Z₀) g₀ N₀ := by
    intro L₀
    filter_upwards [e.sensors L₀,a.nested.order] with s h₁ h₂ j hj
    exact h₁ j (hj.trans_le h₂)
  rw [x.witness.action] at hs
  have hu := (congrArg (fun u => Exchange.Inputs g₀ N₀ x.v.K u (layers Z₀) word₀)
    x.witness.action).mp (a.inputs e.reading)
  have hr := p₀.geometry 1 le_rfl
  have hm := Nat.one_lt_cast.mp (t.T.frame.period_gt.trans_eq hr.width_eq)
  obtain ⟨_,_,_,_,ha,_,_,_⟩ := id x.correct
  obtain ⟨H,hH,hword⟩ := Transport.scores ha x.v.interior x.correct hm hr.index
    (inv_pos.mpr x.entry_pos) hs
  have hfee := Transport.fees ha x.v.interior x.correct hm hr.index (inv_pos.mpr x.entry_pos) hs hu
  exact ⟨H+1,by linarith only [hH],fun r hr ε he =>
    Transport.product hfee hu.base hH hword o r hr he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
