module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Center

/-! Both branches use the same finite panels, the same row,
and the same displacement estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference MeasureTheory Asymptotics
open Meet (PositiveScale window depth)
open Meet.Trajectory (Position)
open Meet.Reading (positive)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (layers gap)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Along ValidStep)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Update (Layers)
open Critical
open Selection.Letter.Packet.Field (Model)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {r : Route A (Word A m)}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l g : Filter ℕ} {w J : ℕ → ℝ}
    {S R a : ℕ → ℕ} {P : ℕ → ℤ → Letters A} {Z : ℕ → Letters A}
    {F G : ℕ → ℤ → Layers A} {D : Detector A X} {v : Letters A}
    {Q : FieldLaw 2} {Δ : ℝ}


open Chain.Scale.Report.Gain.Joining.Passage (Sampling ComparisonData MeasuredPair StationaryPair)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (spreadLayers Exchange valid_along)
open Chain.Scale.Cap.Physical (Stationary)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen fixedEigen_finite)
open NonGaussian MvPowerSeries

variable {V : Model Q Δ m A} {f : ℕ → Layers A} {c : ℝ}
    {T : LatticeFamily} {p : RealTest}
    {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}




variable [FiniteDimensional ℝ X] [l.NeBot]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
theorem pair (h : Offset.Space V g w Z D hκ r f S χ J)
    (hl : l ≤ g) (hn : 0 < n) (μ : Schedule) :
    Fixed l (size D (fun i => layers Z (i+1)) (layers Z) w n) D
      (fun i => layers Z (i+1)) (layers Z) χ ∧
    ∀ {z : ℕ → Letters A}, Linked l w n V.K V.q κ D (fun i _ => z i) (layers Z) →
      StationaryPair V.U.letter V.K hκ μ r l w n D z Z f →
      Fixed l (size D (fun i _ => z i) (layers Z) w n) D (fun i _ => z i) (layers Z) χ := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ _
  obtain ⟨ν,hν,ε,δ,L,W,R,a,hz,hh,h,_,had,ho,hm,axis,hd,u,b,ρ,Y,H,hs,rfl⟩ := h
  have hd := hd μ
  obtain ⟨hu,⟨η₀,hε,start⟩,η₁,hδ,exchange⟩ := had.strong.admits
  obtain ⟨η,_,_,_,hη,_,_,_,hR,_⟩ := had.strong.admits.1
  have hc' := Bridge.lower h (le_max_left ..)
  have ht := Jet.steps h hh hd.backing.coarse hη
  have he := Jet.steps h hh hd.backing.coarse (had.separation hν)
  have hL : ∀ᶠ s in g, 4 ≤ S s ∧ 2*R s ≤ S s ∧ Real.exp (2*R s) ≤ 1+(S s:ℝ) := by
    filter_upwards [h.large] with s hs
    exact ⟨by omega,hs.2⟩
  have hg := Integrability.prices hs hν ho hm (had.strong.temporal hν) (had.strong.spatial hν)
    (Bridge.lower h (le_max_right ..)).windows hL hR ht
  have hv := valid_along hd.valid axis.speed axis.reserve hl hd.order
  have hb := hd.backing.moving axis.speed axis.reserve hl hd.order 0
  have hc := hd.backing.along axis.speed axis.reserve hl hd.order
  have ha : Chain.Scale.Report.Gain.Interior.Available ν V.interior ε l w (layers Z) :=
    fun M B => (hd.available M B).filter_mono hl
  constructor
  · obtain ⟨h,_⟩ := axis.restart hd hl hn
    have hp := hd.backing.moving axis.speed axis.reserve hl hd.order 1
    have source := exchange.source hd.kernel hd.respects hd.small hδ hp hb hc
    exact fixed (hν := hν) h W hc' hl axis.speed hz hh ho hm hd.small hd.kernel hd.respects hu hR ht
      hg he hs hv (Stream.moving hp) (Stream.moving hb)
      (start W hε ha ho hm axis.speed axis.reserve hl hd.order h source)
  intro z h he'
  obtain ⟨F,hp,_⟩ := he'
  have source := hp.source exchange hd.kernel hd.respects hd.small hδ hb hc
  exact fixed (hν := hν) h W hc' hl axis.speed hz hh ho hm hd.small hd.kernel hd.respects hu hR ht
    hg he hs hv (Stream.stationary hp w) (Stream.moving hb)
    (start W hε ha ho hm axis.speed axis.reserve hl hd.order h source)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
