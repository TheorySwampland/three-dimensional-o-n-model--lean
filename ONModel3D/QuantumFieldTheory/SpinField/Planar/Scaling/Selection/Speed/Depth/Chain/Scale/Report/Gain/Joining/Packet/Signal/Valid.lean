module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Rebase.Reader

/-! A single strict entry radius for this table controls the real field family near the normalized center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Filter Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical Topology


universe u

open Selection.Letter.Packet.Field (rebase Trial)
open Spherical.Cell (Arc)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Equator.Rigid (normalizedLaw)
open Recovery.Letter.Restart.Symmetry (Group3)

def probe (Q : FieldLaw 2) (c : Spacing) (ψ : RealTest) : RealTest := (c.val / gain Q) • ψ

def Valid {A : Type} [Fintype A] {m : ℕ} (Q : FieldLaw 2) (Δ : ℝ) (c : Spacing)
    (ψ : RealTest) (β : Group3 →* Equiv.Perm A) (U : Reader A) (K : Channel (width m) A)
    (τ : ℝ) : Prop :=
  ∃ a > τ, ∀ {I : Type u} (l : Filter I) [l.NeBot] [l.IsCountablyGenerated]
    (P : I → FieldLaw 2) (δ : I → ℝ), Arc l Q Δ (probe Q c ψ) P δ →
    Tendsto P l (𝓝 (normalizedLaw Q)) →
      ∀ᶠ i in l, Selection.Letter.Packet.Field.Trial (P i) (δ i) K β (rebase Q c U) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
