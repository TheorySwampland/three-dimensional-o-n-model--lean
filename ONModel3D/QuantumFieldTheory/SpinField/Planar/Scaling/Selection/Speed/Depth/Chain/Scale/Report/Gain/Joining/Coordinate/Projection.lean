module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Signed.Reading

/-! The field observable of an invariant centered cylinder belongs
to the fixed part and has zero vacuum component on every law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Letter.Packet.Field (Model mean mean_norm mean_refine)
open Letter.Packet.Field.Model (ball)
open Letter.Packet.Field.Annulus (Local)
open Spherical (Inner inward)
open Packet.Signed (Scene)
open Packet.Scene (word expand_word)
open Carrier.Balance (FixedOn)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (project)
open Critical.Cut (box_subset)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N : ℕ} {q : Letters A} {L : Reference.Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Spectrum.Base β L q} {κ : ℝ} {R : Spacing}
    {G : Reference.Source} {V : Hilbert q}
    (v : Scene x R κ) (s : Data v.μ K v.Δ) (hg : Reference.Generates G v.μ)

open Spectrum (Admitted)
open Meet.Restart.Tagged
open Spherical.Permutation (sector)

theorem invariant_word (ha : Admitted x V) (hf : FixedOn x.strict n V) :
    Invariant β (Packet.Scene.word x n V) := by
  have h := symmetrize_invariant x (Packet.Scene.word x n V)
  rw [symmetrize_apply,← expand_word hf,ha.invariant] at h
  exact h

theorem invariant_mean {f : Word A n → ℝ} (hi : Invariant β f) (g : Group3) :
    mean v.W n f ∘ Omit.transform g =ᵐ[v.μ.toMeasure] mean v.W n f := by
  let U := x.symmetric.action x.respects
  have ht := v.equivariant.pattern U (fun _ => rfl) (fun _ => rfl)
  filter_upwards [ht] with ω hω
  let e : Equiv.Perm (Word A n) :=
    ⟨U.pattern g n,U.pattern g⁻¹ n,
      fun y => by simpa only [inv_inv] using U.pattern_inv g⁻¹ n y,U.pattern_inv g n⟩
  have he (y : Word A n) : f (e y) = f y := by
    have hh := x.symmetric.pattern x.respects g⁻¹ n y
    rw [inv_inv] at hh
    exact (congrArg f hh).trans (hi g⁻¹ y)
  symm
  refine Fintype.sum_equiv e _ _ fun y => ?_
  exact congrArg₂ (· * ·) (he y).symm (hω g n y).symm

theorem zero_mean (ha : Admitted x V) (hf : FixedOn x.strict n V) :
    (∫ ω, mean v.W n (Packet.Scene.word x n V) ω ∂v.μ.toMeasure) = 0 := by
  rw [Letter.Packet.Field.integral_mean v.actual.draw]
  have h := Meet.Fisher.expand_mean x.strict (Packet.Scene.word x n V)
  rw [← expand_word hf] at h
  exact (Finset.sum_congr rfl fun _ _ => mul_comm ..).trans (h.trans ha.centered)

theorem projected_sector [FiniteDimensional ℝ (Band (magneticExtension K) v.Δ p)]
    (hp : 0 ≤ p) (ha : Admitted x V) (hf : FixedOn x.strict n V) :
    (Band (magneticExtension K) v.Δ p).starProjection (Signed.column v s hg n V) ∈
      sector s v.signed p := by
  rw [Signed.column_apply]
  exact Spherical.Permutation.project_local s v.signed hg _ hp
    (invariant_mean v (invariant_word ha hf)) (zero_mean v ha hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
