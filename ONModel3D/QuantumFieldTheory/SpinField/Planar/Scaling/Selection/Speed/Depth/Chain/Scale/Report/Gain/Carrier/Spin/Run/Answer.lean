module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Operational
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Available
import Mathlib.Tactic.Linarith

/-! Assemble the running calibration around the distinguished
cluster, uniformly in the choice of the common schedule. -/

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

private theorem transfer {A I X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N : ℕ} {K J : Channel (width m) A} {v : Letters A}
    {β φ : Group3 →* Equiv.Perm A} {l : Filter ℕ} {q : ℕ → Letters A}
    {E : Detector A X} {h : K.push v = v} {h' : J.push v = v} {hh : Homogeneous v}
    {hp : ∀ S x, 0 < entries v S x} {hN : E.sites ⊆ box N} {γ : ℝ}
    (hk : K = J) (hb : β = φ) (u : Builds I β l q h hh hp hN γ) :
    Builds I φ l q h' hh hp hN γ := by
  subst J φ
  exact u

def Answers (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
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
    let F := Drive.atLevel ν y P
    let l := axis ν S p Q m L
    ∃ κ₀ > (0:ℝ), κ₀ ≤ 1 ∧
    ∀ {κ η' : ℝ} (hκ : 0 < κ), κ ≤ κ₀ → 0 < η' → ε ≤ η' → η' ≤ δ₀ →
    ∀ r : Tier.Route (A × Tag.Bits) (Word (A × Tag.Bits) m),
      r.kernel = Meet.Terminal.rule (K := K) hc 0 →
      (∀ᶠ i in l, r.Valid (grouped (P i) m) η') →
    ∀ μ : Balance.Schedule, Backing (bits φ) ν hc hκ η' μ r l y F ∧
      ∀ w : ℕ → ℝ, Meet.PositiveScale l w → Reserve l w →
        Responds K v.q (bits φ) hκ μ r l w y F a.detector

theorem answers (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (hs : Pinned.Sealed ν)
    (hR : r₀.val < 1/4096) (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 3 < q)
    (hmid : Middle ν S p Q r₀ C) (hh : Hidden hν S p Q r₀ (2/r₀.val) q D)
    {δ₁ δ₂ : ℝ} (hph : Physical ν δ₁) (hex : Exchange ν δ₂) :
    ∃ ε₀ > (0:ℝ), ∀ᶠ m in atTop,
      Answers hν hS p Q (Equator.Law.dimension p Q) m ε₀ (min δ₁ δ₂) := by
  obtain ⟨ε₁,h₁,hop⟩ := operational hν hS hp hw hQ hR hC hD hq hmid hh
  obtain ⟨ε₂,h₂,htab⟩ := Drive.table hν hS hp hw hs
  obtain ⟨ε₃,h₃,hresponse⟩ := Drive.response.{0} hν
  refine ⟨min ε₁ (min ε₂ ε₃),lt_min h₁ (lt_min h₂ h₃),?_⟩
  filter_upwards [hop] with m hop
  intro A _ _ _ _ c ψ q₀ r n f R e ε d ξ θ δ τ η γ t h hψ φ g D B H χ
    hε hη u ha hi hg hD' hjoint v w he b su a L hacc y K hc P F l
  have := fixedEigen_finite v.system v.orthogonal 3
  have hm : 0 < m := (show 1 ≤ 2 by decide).trans u.wide
  have ht : l ≤ atTop := inf_le_left
  have hk : Compatible (bits φ) K := Lookup.Symmetry.kernel ha hi hg hD' _ _
  obtain ⟨I,hI,N,hN,γ₀,hγ₀,hu⟩ :=
    hop (hε.trans (min_le_left _ _)) hη u ha hi hg hD' hjoint v w he su a L hacc
  have hfix : K.push v.q = v.q := by
    unfold K
    rw [← w.channel]
    exact v.fixed
  have hb := transfer (h' := hfix) w.channel w.action hu
  obtain ⟨κ₀,hκ₀,hκ₁,hr⟩ := htab u.joint.rule hD' ha hi hk
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) hm L
  refine ⟨κ₀,hκ₀,hκ₁,?_⟩
  intro κ η' hκ hκ' hη' hε' hδ route hr' hv μ
  have hbase := hr hκ hκ' hη' hε' (hδ.trans (min_le_left _ _)) hph route hr' l ht (hacc.and hv) μ
  refine ⟨hbase,?_⟩
  intro w₀ hw₀ hrw
  have hq₀ := Table.available u.joint.rule hm L 0 hw₀ hrw ht hacc
  have ho : (0:Site) ∉ K.cell := by
    unfold K
    rw [← w.channel]
    exact v.omitted
  intro l' p' f' M a' hl hM ha' hv' hp' hq' hprep
  exact hresponse hb hγ₀ (hε.trans ((min_le_right _ _).trans (min_le_right _ _))) hq₀ ho hm hw₀ hrw ht
    hex hr' hk (hκ'.trans hκ₁) (hδ.trans (min_le_right _ _)) hbase hl hM ha' hv' hp' hq' hprep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run
