module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Average.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Shell

/-! Approximation of a prescribed finite-energy direction by a finite
letter table on either side of a radial screen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Stress Letter.Packet.Field
open Speed.Depth.Radial.Magnetic.Spin (side side_pos)
open scoped Classical

def screen (N : ℕ) : Spacing := ⟨side N, side_pos N⟩

theorem screen_one (N : ℕ) : 1 ≤ (screen N).val := by
  change 1 ≤ 2 * (N : ℝ) + 1
  linarith [Nat.cast_nonneg (α := ℝ) N]

def Captured {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)
    (T : ℝ) (N : ℕ) (ε : ℝ) (w : cut Q Δ T) : Prop :=
  let := v.system.finite T
  (∃ (c : ℝ) (f : (↥(box N) → A) → ℝ),
    ‖c • (cut Q Δ T).orthogonalProjectionOnto ((v.cylinder f).read v.system) - w‖ < ε) ∧
  (∃ (S : Finset Site) (hS : Low.distant (screen N) S) (c : ℝ) (g : (↥S → A) → ℝ),
    ‖c • (cut Q Δ T).orthogonalProjectionOnto
      (Radial.outward v.system 0 (screen N) ⟨_, (Low.support v hS g).choose_spec⟩) - w‖ < ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
