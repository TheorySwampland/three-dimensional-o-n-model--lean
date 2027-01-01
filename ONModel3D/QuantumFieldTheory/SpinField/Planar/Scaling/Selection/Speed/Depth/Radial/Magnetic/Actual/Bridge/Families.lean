module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Exchange

/-! Instantiate both applications of the physical comparison
with their own preparations but the same calibrated series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge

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
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open NonGaussian MvPowerSeries

variable {V : Model Q Δ m A} {f : ℕ → Layers A} {c : ℝ}
    {T : LatticeFamily} {p : RealTest}
    {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}


open Jet (Solvers Fields Laws)

variable [CompleteSpace X] {ρ : ℝ} {u : ∀ t, Word.Arm.Sampling X (t+1)}
    {Y : Fields X (fun s => chain Z (a s))} {H : Laws A X S}
    {b : Solvers (fun s => chain Z (a s)) S X}

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4096 in
theorem families (W : Physical.System ν V g Z D ε L)
    (had : Admits ν ε δ)
    (axis : Sampling V.K V.q g w κ Z)
    (hd : ComparisonData ν V.interior V.U.letter r V.q g Z D ε δ hκ μ w f)
    (hz : ∀ t, Lower (Z t) κ)
    (ho : (0:Site) ∉ V.K.cell) (hm : 0 < m)
    (hc' : Geometry.Chosen ν V.interior ε κ L g w Z W.N R S a)
    (hs : Jet.Series g R V.U.letter V.interior hκ
      (q := fun s => chain Z (a s)) (fun s t => hz (a s+(t+1)))
      (fun s t => hd.backing.homogeneous (a s+(t+1))) D W.sites hc'.floor u b ρ Y H) :
    Compares V D g w Z hκ μ r f (Jet.row R H) := by
  obtain ⟨hu,⟨η₀,hε,start⟩,η₁,hδ,exchange⟩ := had
  have hu₀ := hu
  obtain ⟨η,_,_,_,hη,_,_,_,hR,_⟩ := hu₀
  have ht := Jet.steps hc' hd.backing.homogeneous hd.backing.coarse hη
  intro l _ hl n hn
  have hv := valid_along hd.valid axis.speed axis.reserve hl hd.order
  have hb := hd.backing.moving axis.speed axis.reserve hl hd.order 0
  have hc := hd.backing.along axis.speed axis.reserve hl hd.order
  have ha : Chain.Scale.Report.Gain.Interior.Available ν V.interior ε l w (layers Z) :=
    fun M B => (hd.available M B).filter_mono hl
  constructor
  · obtain ⟨h,e⟩ := axis.restart hd hl hn
    have hp := hd.backing.moving axis.speed axis.reserve hl hd.order 1
    have source := exchange.source hd.kernel hd.respects hd.small hδ hp hb hc
    refine ⟨h,?_,e⟩
    exact fit h W hc' hl axis.speed hz hd.backing.homogeneous ho hm hd.small hd.kernel
      hd.respects hu hR ht hs hv (Stream.moving hp) (Stream.moving hb)
      (start W hε ha ho hm axis.speed axis.reserve hl hd.order h source)
  intro z h he
  obtain ⟨F,hp,_⟩ := he
  have source := hp.source exchange hd.kernel hd.respects hd.small hδ hb hc
  exact fit h W hc' hl axis.speed hz hd.backing.homogeneous ho hm hd.small hd.kernel
    hd.respects hu hR ht hs hv (Stream.stationary hp w) (Stream.moving hb)
    (start W hε ha ho hm axis.speed axis.reserve hl hd.order h source)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge
end
