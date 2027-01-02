module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Delay.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed.Actual

/-! Keep one physical observation while choosing a common depth and the signed reading times for every retained degree. -/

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
open Fold.Relay.Clock (Fund Budget)
local notation "N₀" => Meet.Weight.actual w₀ a.J'
local notation "B₀" => width m₀^t.j
local notation "mark₀" => Radial.Magnetic.Word.Seed.mark x.v

variable [DecidableEq κ]
    (d₀ : Potential.Directions (Potential.Exact.profile a.C) x.s.setup.orthonormalBasis)


local notation "K₀" => Lag.column x.s.setup.orthonormalBasis.toBasis t.T.result.solution
  (Lag.inserted d₀ e.reading.R word₀ mark₀)
local notation "U₀" => rawColumn w₀ a.J' K₀
local notation "R₀" => t.T.result.solution


theorem Sheet.Report.Observation.measuredSource (hperiod : 8 < t.T.frame.period) :
    Relay.Era.Delay.Source R₀ ω.outer e.reading.R e.outer.raw g₀ w₀ K₀ := by
  intro o
  obtain ⟨D₁,_,u,hρ,hr,Z,_,G,_,β,_,τ,_,H,hH,L₀,_,_,_,N,_,n₀,hu⟩ := e.era d₀ o
  refine ⟨_,hρ,hr,?_⟩
  intro M b hb
  have hw := a.C.axis.speed
  have hm := Relay.Era.Window.multiply hb
  filter_upwards [hm.eventually_ge_atTop 1,hm.eventually (Relay.Era.Window.reserve hw t.T.frame b),
    e.timed d₀ hperiod o M b hb H hH] with D hD hL ht σ₁ hσ
  obtain ⟨d,_,hd⟩ := hu σ₁ hσ
  obtain ⟨c⟩ := Relay.Clock.prepare u.u o 2 2 σ₁
  let A₂ := max (Relay.Record.request u m₀ σ₁ H) (2*(Reconcile.Endpoint.length t.T.frame:ℝ)*H+3)
  have h₀ := hd _ le_rfl 2 le_rfl c A₂ (le_max_left ..) 1 1
  have h₁ := (Relay.Era.Window.late hw a.nested.short hD).eventually h₀
  refine ⟨d,?_⟩
  filter_upwards [h₁,Relay.Era.Window.length hw hD hL hσ.1 d,ht σ₁ hσ A₂ (le_max_right ..)]
    with s hy hh hs v hv z hz
  obtain ⟨y⟩ := hy
  obtain ⟨r⟩ := y.read v hv
  exact e.armRecord d₀ y v z hz r (hs y (hh y.n y.cut).1 v hv r)
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
