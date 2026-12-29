module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move

/-! The common changing frames realize the averaged expansion rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {S : Finset Sweep.Site → ℝ} {M κ : ℝ}

theorem motion (hs : StripEntropy S M) (he : ExteriorMonotone S) (hf : Inner.FlipInvariant S) :
    Motion S M := by
  intro r d w q t H p _ hw
  exact Move.le hs he hf (side hs he) p le_rfl hw

theorem rule_of (hs : StripEntropy S M) (he : ExteriorMonotone S) (hf : Inner.FlipInvariant S)
    (hi : ∀ {q : ℝ}, 0 < q → q ≤ 1/8000 → ∃ D : ℝ, 0 ≤ D ∧ Opened S q D)
    (hk : 1/8 ≤ κ) (hκ : κ < 1) : Rate.Rule (G S) κ :=
  Motion.rule (motion hs he hf) hs hi hk hκ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
