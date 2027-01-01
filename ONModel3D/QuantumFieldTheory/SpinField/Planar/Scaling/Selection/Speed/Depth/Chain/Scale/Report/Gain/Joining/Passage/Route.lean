module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Lookup

/-! The route is selected only once for the whole lookup lattice.
Its witness gives the exact channel and group action of the model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

open Filter Finset MeasureTheory Reference Stress
open Critical Stress.Fixed Stress.Fixed.Construction Meet
open NonGaussian (betaChi)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant Arranged)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Selection.Network.Height.Window (readings synth inner outer)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Equator.Window.Prediction (gap)
open Equator.Rigid (normalizedLaw Measured)
open Selection.Network.Eliminate (sampleMesh)
open ContinuousLinearMap (adjoint)
open Selection.Letter.Period (StationaryCoordinates)
open Selection.Network.Height (Hidden half)
open Selection.Network.Eliminate.Origin (Middle)
open Equator.Rigid (Growth)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Contact (model_positive)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen_finite)
open Drive (Physical Exchange Builds Backing Responds)
open Recovery.Layer.Band.Tree (grouped)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ C D q : ℝ} {r₀ : Spacing}

open Joining.Passage (Advances Compares both_comparisons)

def Aligned {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    (ν : ProbabilityMeasure Ω) (v : Model Q Δ m A) (r : Tier.Route A (Word A m))
    (l : Filter ℕ) (y : ℕ → Letters A) (E : Detector A X) (ε δ : ℝ) : Prop :=
  (∃ J, Nonempty (Radial.Magnetic.Actual.Physical.System ν v l y E ε J)) ∧
    Joining.Passage.Registered ν v.K v.U.letter r v.q l y E ε δ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
theorem Comparisons.route {m : ℕ} {ε₀ δ₀ : ℝ} {hν : IsFreeBoundaryState betaChi ν}
    {hS : IsRawField S} (a : Comparisons hν hS p Q Δ m ε₀ δ₀)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {c : Spacing} {ψ : RealTest} {q₀ r n : ℕ} {f : Piece.Row q₀ r → RealTest}
    {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
    {ε d ξ θ δ τ η γ t : ℝ} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {φ : Group3 →* Equiv.Perm A} {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row q₀ r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {B H χ η' : ℝ}, 0 < η' → ε ≤ η' → η' ≤ δ₀ → ε ≤ ε₀ → η ≤ 1/2 →
    Lookup.Prepared hν hS p Q Δ c h hψ φ ξ θ δ τ η γ t g D m →
    Ladder.Runs hν hS p Q c h hψ ξ g m ((width m:ℝ)^Δ) t D η' →
    Adapted f R φ → Invariant ψ → Arranged g →
    Lookup.Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D →
    (Meet.Restart.joint hν S p Q c).NeBot →
    ∀ (v : Model Q Δ m (A × Tag.Bits)), Lookup.Witness hν S p c h ψ ξ τ g t D φ v →
      Low.Outer v → ∀ {b : ℕ} (u : Low.Setup v b)
      (a : StationaryCoordinates v.K u.orthonormalBasis.toBasis
        (Letter.Center.Test.words v.estimates u.dynamics.Q) v.q u.dynamics.F),
    ∃ route : Tier.Route (A × Tag.Bits) (Word (A × Tag.Bits) m),
      route.kernel = Meet.Terminal.rule v.interior 0 ∧ ∀ L : ℕ,
        let y := Lookup.letters hν S h ψ ξ g m ((width m:ℝ)^Δ) t D L
        Aligned ν v route (axis ν S p Q m L) y a.detector ε η' := by
  intro A _ _ _ _ c ψ q₀ r n f R e ε d ξ θ δ τ η γ t h hψ φ g D B H χ η'
    hη' hε' hδ hε hη u hrun ha hi hg hD' hjoint v w he b su data
  obtain ⟨route,hr,hgo⟩ := Trace.route hp hQ hjoint u hrun hη'
  refine ⟨route,?_,?_⟩
  · have hker {m : ℕ} {K J : Channel (width m) (A × Tag.Bits)}
        (hk : K = J) (hc : Meet.Mixing.Interior K) (hj : Meet.Mixing.Interior J) :
        Meet.Terminal.rule hc 0 = Meet.Terminal.rule hj 0 := by subst J; rfl
    exact hr.trans (hker w.channel.symm _ _)
  intro L y
  obtain ⟨hacc,hvalid⟩ := hgo L
  have hpair := a hε hη u ha hi hg hD' hjoint v w he su data L hacc η' hη' hε' hδ route hr hvalid
  refine ⟨hpair.1,?_⟩
  exact Eq.mp (congrArg₂ (fun K β => Joining.Passage.Registered ν K β route v.q
    (axis ν S p Q m L) y data.detector ε η') w.channel.symm w.action.symm) hpair.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run
end
