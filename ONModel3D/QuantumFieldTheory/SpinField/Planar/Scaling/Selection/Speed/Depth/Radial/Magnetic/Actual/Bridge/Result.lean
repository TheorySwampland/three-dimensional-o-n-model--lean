module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Families
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry.Select

/-! The stationary word law and every moving comparison have
one common physical expansion. -/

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


def JointRows (st : Stationary V) (g : Filter ℕ) (w : ℕ → ℝ)
    (Z : ℕ → Letters A) (hκ : 0 < κ) (r : Route A (Word A m))
    (f : ℕ → Layers A) : Prop :=
  ∃ (S : ℕ → ℕ) (χ : ∀ s, ℕ → ↥(fixedEigen V.system V.orthogonal 3) → Reverse.Row A (S s)),
    Ray.Aligned g (layers Z) st.setup.orthonormalBasis.toBasis st.coordinates.detector
      (fun t => subst st.coordinates.inverse (Letter.Center.Test.words V.estimates st.setup.dynamics.Q t))
      χ ∧ ∀ μ : Schedule, Compares V st.coordinates.detector g w Z hκ μ r f χ

variable [g.NeBot]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem joint_rows (st : Stationary V) (hν : IsFreeBoundaryState betaChi ν)
    (hT : IsRawField T) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν T p)
    (W : Physical.System ν V g Z st.coordinates.detector ε L)
    (had : Admits ν ε δ)
    (axis : Sampling V.K V.q g w κ Z)
    (hd : ∀ μ : Schedule, ComparisonData ν V.interior V.U.letter r V.q g Z st.coordinates.detector ε δ hκ μ w f)
    (hJ : Common g w J) (hlip : ∀ i j, J i ≤ (Nat.dist i j : ℝ) + J j)
    (ho : (0:Site) ∉ V.K.cell) (hm : 0 < m) :
    JointRows st g w Z hκ r f := by
  have : FiniteDimensional ℝ ↥(fixedEigen V.system V.orthogonal 3) :=
    fixedEigen_finite V.system V.orthogonal 3
  have : CompleteSpace ↥(fixedEigen V.system V.orthogonal 3) :=
    FiniteDimensional.completeSpace ℝ _
  have hd₀ := hd (Chain.Scale.Report.Gain.Carrier.Balance.Phase.schedule 0)
  obtain ⟨η,_,_,_,hη,_,_,_,hR,_⟩ := had.1
  have hz (i : ℕ) : Lower (Z i) κ := by
    simpa only [layers,Nat.add_zero,move,add_zero,Int.toNat_natCast] using
      (axis.track le_rfl 0).floor i 0
  obtain ⟨R,S,a,hc⟩ := Geometry.choose axis.speed hJ hlip hd₀.available (axis.track le_rfl 0) W.N L
  let u := fun t => Classical.choice (Word.Arm.sampling ↥(fixedEigen V.system V.orthogonal 3) (t+1))
  have hq (s i : ℕ) : Lower (chain Z (a s) i) κ := hz _
  obtain ⟨b,ρ,Y,H,hs,ha⟩ := Jet.setup st hν hT hp hQ W u hκ hq hd₀.backing.homogeneous ho hm
    (axis.lower _ axis.fixed) hR hη hd₀.backing.coarse hc
  exact ⟨S,Jet.row R H,ha,fun μ => families W had axis (hd μ) hz ho hm hc hs⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge
end
