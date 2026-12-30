module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Block.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Height
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Kernel.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! Every sufficiently large harmonic table supplies a physical
system for all jet orders on the same sequence of measurement windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical

open Chain Chain.Scale Chain.Scale.Report Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin (exists_removal fixedMatrix)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (identify raw_removal weak_joint)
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
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ C D q : ℝ} {r₀ : Spacing}

def Operational (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (Q : FieldLaw 2) (Δ : ℝ) (m : ℕ) (ε₀ : ℝ) : Prop :=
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
    ∃ J : ℕ, Nonempty (System ν v (axis ν S p Q m L) y a.detector ε J)

theorem operational (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (hR : r₀.val < 1/4096)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 3 < q) (hmid : Middle ν S p Q r₀ C)
    (hh : Hidden hν S p Q r₀ (2/r₀.val) q D) :
    ∃ ε₀ > (0:ℝ), ∀ᶠ m in atTop, Operational hν hS p Q (Equator.Law.dimension p Q) m ε₀ := by
  let Δ := Equator.Law.dimension p Q
  have s := Radial.of_measured hν hS hp hw hQ
  have hj := Selection.Letter.Packet.Field.Plane.Vertex.joint s hν hS hp hQ
  have ho : Interaction.OrthogonalLaw (normalizedLaw Q) :=
    Thermal.Infrared.Wedge.Kernel.scaled_orthogonal (Equator.Rigid.cluster_orthogonal hν hS hQ)
      (gain Q)
  obtain ⟨sample⟩ := Annulus.Symmetry.Physical.sample hν hS hp hQ s
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hΔ : 1/2 < Δ := by
    have he := (hg.calibrated hν hS hp hQ (Meet.Restart.scales s.covariance)).1
    unfold Δ
    linarith only [he,hg.gap]
  obtain ⟨H,hH,pin⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  obtain ⟨δ,hδ,_,hlow,hfin,I,hI,b,hc₁,F,C₁,hC₁,_,hf,hrem⟩ :=
    exists_removal hν hS hp hQ s hR hC hD hq hmid hh
  have hc : (half r₀).val ≤ r₀.val := (half_lt_self r₀.property).le
  have hR' : r₀.val ≤ 1 := hR.le.trans (by norm_num)
  obtain ⟨ε₀,hε₀,J,hbuild⟩ := applies I hν hH pin
  refine ⟨ε₀,hε₀,?_⟩
  have hp' : 3 < 3+10*δ := by linarith only [hδ]
  filter_upwards [hrem H hH pin,Pin.Block.rates r₀ hp',identify hν hS hp hQ s hj ho sample hΔ hR'
    hp' hlow] with m hr hrates hid
  obtain ⟨Y,_,hclose,hy,hd,η₀,hη₀,U,hU,hr⟩ := hr
  obtain ⟨hm,γ₀,hγ₀,hid⟩ := hid
  intro A _ _ _ _ c ψ q₀ r n f R e ε d ξ θ δ' τ η γ t h hψ φ g D B H' χ
    hε hη u ha hi hg' hD' hjoint v w he b₀ su a L hacc y
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box a.detector.sites).exists
  obtain ⟨A₀,hA₀,hr'⟩ := raw_removal hν hS hp hQ s b F Y u.wide hC₁ hU hr L
  obtain ⟨W,hW₁,hW₂,hactive,hmatch,κ₁,hκ₁,hlayout⟩ := Spin.Run.witness hp hw hQ hj hm hR hc hc₁ b F Y hA₀ hclose hr'
    (weak_joint u.joint hη) ha hi hg' u.gap hD' hacc hjoint w
  obtain ⟨κ,hκ,_,hv⟩ := Lookup.common_lower hν S h ψ ξ g m ((width m:ℝ)^Δ) t hD'
  have hq' : Lower v.q κ := hv v.q (by rw [← w.channel]; exact v.fixed)
  have hm' := (show 1 ≤ 2 by decide).trans u.wide
  have := fixedEigen_finite v.system v.orthogonal 3
  have := FiniteDimensional.completeSpace ℝ (Annulus.Symmetry.fixedEigen v.system v.orthogonal 3)
  obtain ⟨P,hP,hbound⟩ : ∃ P > (0:ℝ), Bounded W (axis ν S p Q m L) P := by
    rw [hlayout]
    exact bounded hν hS _ b F Y hp hQ v.system hm' hc hc₁ hclose hκ₁ hA₀
  refine ⟨J,?_⟩
  rw [← hW₁]
  refine hbuild hm' (hW₁.le.trans hε) (by rw [hW₂]; exact hη₀) hactive hmatch ?_ hP hbound
    (hid v su he hκ hq' hc b F Y hf hy hclose hd a hN) hγ₀
  intro ι G K c' C' V hc' hV
  obtain ⟨d',_⟩ := Pin.Block.window v sample hj hΔ hm hc hR' b F Y hp' hlow hrates
    hf hy hclose hd hc' hV
  exact ⟨d'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
end
