module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Strong

/-! Choose a single family of directions and physical panels for
all schedules, retaining the exact finite equations for its rows. -/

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
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen fixedEigen_finite)
open NonGaussian MvPowerSeries

variable {V : Model Q Δ m A} {f : ℕ → Layers A} {c : ℝ}
    {T : LatticeFamily} {p : RealTest}
    {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}



omit [Nonempty A] in
theorem lower {L₀ : ℕ} (h : Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (hl : L₀ ≤ L) : Geometry.Chosen ν hc ε κ L₀ g w Z N R S a :=
  ⟨h.positions,h.hr,h.hs,h.floor,h.spans,h.large,h.windows.lower hl,h.room,h.buffer⟩

variable [g.NeBot]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem strong_rows (st : Stationary V) (hν : IsFreeBoundaryState betaChi ν)
    (hT : IsRawField T) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν T p)
    (W : Physical.System ν V g Z st.coordinates.detector ε L)
    (had : StrongAdmits ν ε δ)
    (axis : Sampling V.K V.q g w κ Z)
    (hd : ∀ μ : Schedule, ComparisonData ν V.interior V.U.letter r V.q g Z st.coordinates.detector ε δ hκ μ w f)
    (hJ : Common g w J) (hlip : ∀ i j, J i ≤ (Nat.dist i j : ℝ) + J j)
    (ho : (0:Site) ∉ V.K.cell) (hm : 0 < m) :
    StrongRows st g w Z hκ r f := by
  have : FiniteDimensional ℝ ↥(fixedEigen V.system V.orthogonal 3) :=
    fixedEigen_finite V.system V.orthogonal 3
  have : CompleteSpace ↥(fixedEigen V.system V.orthogonal 3) :=
    FiniteDimensional.completeSpace ℝ _
  have hd₀ := hd (Chain.Scale.Report.Gain.Carrier.Balance.Phase.schedule 0)
  obtain ⟨η,_,_,_,hη,_,_,_,hR,_⟩ := had.admits.1
  have hz (i : ℕ) : Lower (Z i) κ := by
    simpa only [layers,Nat.add_zero,move,add_zero,Int.toNat_natCast] using
      (axis.track le_rfl 0).floor i 0
  obtain ⟨R,S,a,hwide⟩ := Geometry.choose axis.speed hJ hlip hd₀.available (axis.track le_rfl 0) W.N (max L (level hν))
  have hc := lower hwide (le_max_left _ _)
  have hlev := lower hwide (le_max_right _ _)
  let u := fun t => Classical.choice (Word.Arm.sampling ↥(fixedEigen V.system V.orthogonal 3) (t+1))
  have hq (s i : ℕ) : Lower (chain Z (a s) i) κ := hz _
  obtain ⟨b,ρ,Y,H,hs,ha⟩ := Jet.setup st hν hT hp hQ W u hκ hq hd₀.backing.homogeneous ho hm
    (axis.lower _ axis.fixed) hR hη hd₀.backing.coarse hc
  refine ⟨S,Jet.row R H,ha,(fun μ => families W had.admits axis (hd μ) hz ho hm hc hs),?_⟩
  exact ⟨ν,hν,ε,δ,η,W.N,R,a,W.sites,hq,hd₀.backing.homogeneous,hlev,had,ho,hm,hR,
    Jet.steps hc hd₀.backing.homogeneous hd₀.backing.coarse hη,u,b,ρ,Y,H,hs,rfl⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge
end
