module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.End.Deduct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front

/-! # From a single comparison strip to all profiles -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.End

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner TwoSided Inner.Polygon

variable {S : Finset Sweep.Site → ℝ} {b R c y : ℝ} {f : ℝ → ℝ}

theorem shortfall {A : ℝ} (hs : StripEntropy S b) (hφ : Inner.FlipInvariant S) (hR : 0 < R)
    (ha : stripRate S (4*R) ≤ 2 * fee S R + A/R) : Front.Shortfall S R A :=
  fun _ hf hb hl hr => ha.trans (add_le_add_left (deduct hs hφ hR hf hb hl hr) _)

theorem local_of_fee {C D : ℝ} (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hφ : Inner.FlipInvariant S)
    (h : ∀ R B : ℝ, 0 < R → D ≤ R → 0 ≤ B → Envelope.Within S (2*R) B →
      stripRate S (4*R) ≤ 2 * fee S R + C*(1+B)/R) : Envelope.Local S (4*C+24) D :=
  Front.local_of_ends hs he fun R B hR hD hB hw =>
    shortfall hs hφ hR (h R B hR hD hB hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.End
end
