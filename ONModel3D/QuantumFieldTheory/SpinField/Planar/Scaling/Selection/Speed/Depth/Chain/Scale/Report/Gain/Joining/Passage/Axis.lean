module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Operational
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Answer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Actual.Lookup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Exchange

/-! After fixing a valid route, decrease the common atom floor once.
Every schedule then works for both the next level and the stationary
comparison, at every admissible time scale. -/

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

def Comparisons (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (m : ℕ) (ε₀ δ₀ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {c : Spacing} {ψ : RealTest} {q₀ r n : ℕ} {f : Piece.Row q₀ r → RealTest}
    {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
    {ε d ξ θ δ τ η γ t : ℝ} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {φ : Group3 →* Equiv.Perm A} {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row q₀ r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {B H χ : ℝ}, ε ≤ ε₀ → η ≤ 1/2 →
    Lookup.Prepared hν hS p Q Δ c h hψ φ ξ θ δ τ η γ t g D m →
    Adapted f R φ → Invariant ψ → Arranged g →
    Lookup.Approximation (Normalize.table ↥(box n) t (Tag.channel e R ξ)) B H χ D →
    (Meet.Restart.joint hν S p Q c).NeBot →
    ∀ (v : Model Q Δ m (A × Tag.Bits)), Lookup.Witness hν S p c h ψ ξ τ g t D φ v →
      Low.Outer v → ∀ {b : ℕ} (u : Low.Setup v b)
      (a : StationaryCoordinates v.K u.orthonormalBasis.toBasis
        (Letter.Center.Test.words v.estimates u.dynamics.Q) v.q u.dynamics.F),
    ∀ L : ℕ, (∀ᶠ i in axis ν S p Q m L, Chain.accepted ν g m ((width m:ℝ)^Δ) t L i) →
    let y := Lookup.letters hν S h ψ ξ g m ((width m:ℝ)^Δ) t D L
    let K := Lookup.channel ψ f g m ((width m:ℝ)^Δ) D
    let hc := Lookup.interior ψ f g m ((width m:ℝ)^Δ) D
    let P := Lookup.masked hν hS h hψ (Chain.accepted ν g m ((width m:ℝ)^Δ) t L)
      ξ g m ((width m:ℝ)^Δ) D L
    let l := axis ν S p Q m L
    ∀ η' : ℝ, 0 < η' → ε ≤ η' → η' ≤ δ₀ →
    ∀ r : Tier.Route (A × Tag.Bits) (Word (A × Tag.Bits) m),
      r.kernel = Meet.Terminal.rule (K := K) hc 0 →
      (∀ᶠ i in l, r.Valid (grouped (P i) m) η') →
    (∃ J, Nonempty (Radial.Magnetic.Actual.Physical.System ν v l y a.detector ε J)) ∧
      Joining.Passage.Registered ν K (bits φ) r v.q l y a.detector ε η'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run
end
