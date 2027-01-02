module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Trace.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Dilated.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Refined
import Mathlib.Tactic.Linarith

/-! Choose the actual arm and the terminal sensor before selecting the individual insertion and its external accuracy. -/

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

open Chain.Scale.Report (layers)
open Relay.Trace.Request (Delivery)

local notation "N₀" => Meet.Weight.actual w₀ a.J'
local notation "B₀" => width m₀^t.j
local notation "mark₀" => Radial.Magnetic.Word.Seed.mark x.v
local notation "V₀" => (fun s j => Lag.charge d e.reading.R s j)

theorem Sheet.Report.Observation.trace_delivery :
    Delivery hν x.ψ x.e x.ξ (min x.τ (x.δ/2)) x.v.interior x.v.U.letter (layers Z₀)
      g₀ N₀ word₀ V₀ t.T.frame t.T.book mark₀ := by
  intro o
  obtain ⟨D₁,_,a₀,_,_,Z,_,G,_,β,_,H,_,L₀,_,_,_,N₁,hN₁,n₀,hu⟩ := e.dilated d o
  refine ⟨N₁,hN₁,?_⟩
  intro N hN
  have hgeo := p₀.geometry N (by omega)
  have hB : 1 ≤ B₀ := one_le_pow₀ (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _)
  have hg := Relay.Trace.Stop.growth_positive a₀
  refine ⟨Relay.Trace.growth a₀.u+2,by linarith only [hg],?_⟩
  intro C hC ε hε σ₀ hσ M hM Lmin K hK
  obtain ⟨hs,hα,hα'⟩ := Relay.Trace.Request.loss hC hε hσ
  obtain ⟨c,hq⟩ := Relay.Trace.Stop.issue a₀ t.T.frame o K m₀ N hB hs.1 hα hα' hM
  let D := TreeJet.Layout.budget m₀ N
  have hr := hu N hN D le_rfl C hC _ hs 2 c 1 zero_le_one Lmin
  have ht : Tendsto (fun z : ℕ × ℕ => C*z.2) (TreeJet.late g₀ N₀) atTop :=
    tendsto_atTop_mono (fun z => Nat.le_mul_of_pos_left _ hC) TreeJet.late_high
  have ha := Relay.Trace.Range.available hgeo x.v.interior L.small.le p₀.small
  filter_upwards [hr,ht.eventually hq,ht.eventually ha,
    TreeJet.late_high.eventually (Relay.Trace.Request.enough C N),
    TreeJet.late_high.eventually (Relay.Trace.Range.scope hK C)]
    with z hready hquote havailable hsize hscope hfit u hu₀ hu₁ hprice
  obtain ⟨v⟩ := hready hfit
  exact v.result hquote hC hs.1 hM (le_refl D) (hscope u hu₀ hu₁) t.T.period hgeo.ratio
    havailable hsize hprice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
