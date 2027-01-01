module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Decay

/-! The tangent contraction uses one common localization radius and
one influence bound. No stationary potential is assumed here. -/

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

open Spherical.Permutation (sector)
open Meet.Restart.Tagged.Omit (Influence)


variable {I : Type} {l : Filter I} {z : I → Letters A} {y : ∀ i, Spectrum.Base β L (z i)}
    {k : I → Kernel 2} {G' : I → Reference.Source} {C d δ a : ℝ} {j : ℕ}
    (u : ∀ i, Scene (y i) R κ) (si : ∀ i, Data (u i).μ (k i) (u i).Δ)
    (hi : ∀ i, Reference.Generates (G' i) (u i).μ)

theorem tangent_decay (h : Decorrelation.Cuts l (fun i => (u i).μ)) (ha : a ≤ 1/2)
    (he : ∀ᶠ i in l, (u i).u = a) (hδ : 0 ≤ δ) (hs : (width m:ℝ)^3*δ^2 < 1)
    (hL : Influence L δ) (hj : 2 ≤ j) :
    ∃ B ≥ (1:ℝ), ∃ d > (0:ℝ), ∀ᶠ i in l, Packet.Damped (u i).μ (u i).u β
      (Letter.Packet.Field.G (u i).Δ L (u i).W) j d B := by
  have h₀ : ∀ᶠ i in l, ConformalLaw (u i).μ (u i).Δ ∧ Meet.Mixing.Interior L ∧
      Influence L δ ∧ Letter.Packet.Field.Contraction (u i).μ a β
        (Letter.Packet.Field.G (u i).Δ L (u i).W) := by
    filter_upwards [he] with i hi
    exact ⟨(u i).conformal,(y i).interior,hL,hi ▸ (u i).contract⟩
  obtain ⟨B,hB,d,hd,ht⟩ := Response.decay (K := fun _ => L) (φ := β)
    (W := fun i => (u i).W) (Δ := fun i => (u i).Δ) h ha hδ hs h₀ hj
  refine ⟨B,hB,d,hd,?_⟩
  filter_upwards [he,ht] with i h₁ h₂
  rw [h₁]
  exact h₂

variable [Nonempty A]

theorem kernel_bound (hr : Packet.Signed.Rates m R κ p d C B n t b)
    (hp : 0 ≤ p) (hC : 1 ≤ C) (hb : 0 ≤ b) (hj : 2 ≤ j)
    (hd : Spherical.Heat.Decay s hg R m p (2*j) C)
    (ht : Packet.Damped v.μ v.u β (Letter.Packet.Field.G v.Δ L v.W) j d B)
    [FiniteDimensional ℝ (Band (magneticExtension K) v.Δ p)]
    [FiniteDimensional ℝ (sector s v.signed p)]
    (e : sector s v.signed p ≃ₗ[ℝ] F) :
    Damps x (Signed.read v s hg (sector_valid v s p) e) j n t b := by
  intro f k N H r w hw he hk hh _
  refine hr.kernel hp hC hb v hj hd ht w ?_ he hk hh
  intro l X ha hf hx
  rw [hw] at hx
  exact off_sector v s hg hp e ha hf hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
