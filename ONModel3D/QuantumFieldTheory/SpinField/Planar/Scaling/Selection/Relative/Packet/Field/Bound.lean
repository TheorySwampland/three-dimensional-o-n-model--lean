module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Moment

/-! Combine the one-site influence bound with actual compact
radial propagation. The color count is fixed before choosing the
block width and before the moment order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Stress Critical
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Tagged.Omit (Influence)

variable {Q : FieldLaw 2} {A : Type} [Fintype A] {m : ℕ}
    {Δ a : ℝ} {φ : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {W : Reader A}

def Small (K : Channel (width m) A) : Prop :=
  ∃ κ ≥ (0:ℝ), 16*8^3*κ*(width m:ℝ)^(3/2:ℝ) ≤ 1 ∧ Influence K κ

theorem response (s : Radial.System Q Δ) (c : Spacing) (ha : a < 1/2)
    (hc : Meet.Mixing.Interior K) (hs : Small K)
    (h : Contraction (Q.map fun ω => c.val • ω) a φ (G Δ K W)) (p : ℕ) (hp : 2 ≤ p) :
    Damped (Q.map fun ω => c.val • ω) a φ (G Δ K W) p := by
  obtain ⟨k,hk,hs,hi⟩ := hs
  refine h.damped (fun j hj => ?_) p hp
  refine Mixture.step hc (Recovery.Layer.Match.Sphere.conformal_map s.covariance c.val)
    (by omega : 2 ≤ j) (by decide : 0 < 8) hi hk ?_ ?_ W
  · simpa only [Nat.cast_ofNat] using hs
  simpa only [Nat.cast_ofNat] using Radial.mixed s c ha m j K.cell φ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
