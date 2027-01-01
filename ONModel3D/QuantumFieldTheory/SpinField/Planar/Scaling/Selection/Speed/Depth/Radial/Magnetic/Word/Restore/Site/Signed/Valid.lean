module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Arc

/-! Keep the entry tolerance valid over all moving signed laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical Reference Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field (rebase)
open Spherical.Cell (SignedArc)
open Equator.Rigid (normalizedLaw)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Topology

def SignedValid {A : Type} [Fintype A] {m : ℕ} (Q : FieldLaw 2) (Δ : ℝ) (c : Spacing)
    (ψ : RealTest) (β : Group3 →* Equiv.Perm A) (U : Reader A) (K : Channel (width m) A)
    (τ : ℝ) : Prop :=
  ∃ a > τ, ∀ {I : Type} (l : Filter I) [l.NeBot] [l.IsCountablyGenerated]
    (P : I → FieldLaw 2) (δ : I → ℝ), SignedArc l Q Δ (probe Q c ψ) P δ →
    Tendsto P l (𝓝 (normalizedLaw Q)) →
      ∀ᶠ i in l, Selection.Letter.Packet.Field.Trial (P i) (δ i) K β (rebase Q c U) a

theorem SignedValid.toValid {A : Type} [Fintype A] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {c : Spacing}
    {ψ : RealTest} {β : Group3 →* Equiv.Perm A} {U : Reader A} {K : Channel (width m) A}
    {τ : ℝ} (h : SignedValid Q Δ c ψ β U K τ) :
    Valid.{0} Q Δ c ψ β U K τ := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  intro I l _ _ P δ hA
  exact h l P δ hA.signed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
