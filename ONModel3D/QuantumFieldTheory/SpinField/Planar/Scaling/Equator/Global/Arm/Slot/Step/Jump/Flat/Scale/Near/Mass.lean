module

public import UniqueCFT.Entropy.Loop.Corner.Force

/-! The sharp corner has a known projected force at radius zero.
Dividing by the sine gives the integral along the sloping ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near

open Filter MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {M K β : ℝ}

theorem mass (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hb : β ∈ Ioo 0 (π/2)) :
    (∫ x in Ioi 0, Lo S β x) = stripCeiling S / 2 * (1-cos β) / sin β := by
  have h := (one_force hs hf he hK hh (s := 0) le_rfl hb).2
  change oneForce S 0 β = _ at h
  rw [oneForce_zero hf hb] at h
  exact (eq_div_iff (acute_sine hb).ne').mpr ((mul_comm _ _).trans h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near
end
