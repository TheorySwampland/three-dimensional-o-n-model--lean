module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Available
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the same two physical sensors for the terminal comparisons and
the transfer. The chosen small growth rate fits the decay rate before
the common stopping power is fixed. -/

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


open Reconcile
open Chain.Scale.Report (layers)
open Relay.Clock (Budget)
local notation "T₀" => Meet.Weight.actual w₀ a.J'
local notation "B₀" => width m₀^t.j
local notation "mark₀" => Radial.Magnetic.Word.Seed.mark x.v
local notation "P₀" => Lag.Cross.length t.T.book

variable [DecidableEq κ]
    (d₀ : Potential.Directions (Potential.Exact.profile a.C) x.s.setup.orthonormalBasis)

local notation "Y₀" => Lag.inserted d₀ e.reading.R word₀ mark₀

set_option maxHeartbeats 6400000 in
theorem Sheet.Report.Observation.terminal_rotation (o : ℕ) :
    Projection.Column.Close t.T.frame t.T.book Y₀ g₀ T₀ o := by
  obtain ⟨_,_,_,_,hg,_⟩ := id x.correct
  obtain ⟨D₁,_,u,hpos,hsmall,Z,_,G,_,β,_,τ,_,H,_,L₀,_,_,_,N,_,n₀,hw₀⟩ := e.era d₀ o
  have hm : 1 < width m₀ := Nat.one_lt_cast.mp (t.T.frame.period_gt.trans_eq t.T.period)
  have hB : 1 < B₀ := one_lt_pow₀ hm t.depth.ne'
  have hγ := Relay.Near.nonnegative (Nat.one_le_cast.mpr hB.le) (Relay.Clock.base_one u.u 2)
  obtain ⟨price,hprice,hpick⟩ := Projection.Column.choose_sigma hpos hsmall hγ
    (Lag.Band.span_pos t.T.frame) P₀
  have hwidth : 0 < (width m₀:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hm)
  let r : Spacing := ⟨min p₀.ρ.val (width m₀:ℝ)⁻¹,lt_min p₀.ρ.property (inv_pos.mpr hwidth)⟩
  have hr : (width m₀:ℝ)*r.val ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right ..) hwidth.le).trans_eq (mul_inv_cancel₀ hwidth.ne')
  have hr' : 64*r.val ≤ 64*p₀.ρ.val :=
    mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)
  let hv := a.inputs e.reading
  obtain ⟨Lmin,_,n₁,p₁,hp₁,hcost,hcal⟩ := Shift.available (q := layers Z₀) (U := word₀)
    hν x.correct (inv_pos.mpr x.entry_pos) hm x.v.interior hg hv.production hv.internal
    hv.respects x.marked hv.baseline hv.consistent hv.base hv.forward hv.shifted o P₀
    (Relay.Positive.inner r) (fun _ => Projection.Column.demand P₀ (Relay.Record.radiusCost m₀))
    price hprice
  obtain ⟨σ₁,hσ,hσ₁,hgap,hp,c,q',hbnd,hc⟩ :=
    hpick _ _ p₁.decay_pos p₁.cap_pos
  have hl := (mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ (P₀:ℝ)+1 by positivity)).trans hp
  obtain ⟨d,_,hscene⟩ := hw₀ σ₁ ⟨hσ,by linarith only [hgap,p₁.small]⟩
  obtain ⟨t₁⟩ := Relay.Clock.prepare u.u o 2 2 σ₁
  let A₂ := max (Relay.Record.request u m₀ σ₁ H) (p₁.power+10)
  let D := TreeJet.Layout.budget m₀ N
  have ht := hscene D le_rfl 2 le_rfl t₁ A₂ (le_max_left ..) 0 Lmin
  exact Projection.Column.window (a := u) (t := t₁) (e := E) (ρ₁ := r)
    (V := fun s j => Lag.charge d₀ e.reading.R s j) (lab := mark₀) (hν := hν)
    (g := g₀) (T := T₀) (U := word₀) (hc := x.v.interior) hv t.T.period
    (p₀.geometry 1 le_rfl).short L.small.le p₀.margin (hr'.trans p₀.span)
    (hr'.trans p₀.small) hr le_rfl hσ hσ₁ hl hgap (le_max_right ..) hp₁ hbnd hc
    (charged e.reading d₀ o) hcal ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
