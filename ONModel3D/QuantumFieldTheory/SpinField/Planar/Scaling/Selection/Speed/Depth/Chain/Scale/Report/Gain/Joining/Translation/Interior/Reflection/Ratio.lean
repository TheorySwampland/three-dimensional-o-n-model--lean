module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Couple
import Mathlib.Tactic.Ring

/-! The ratio of two ordinary magnetic pairs supplies exactly the leg multiplier for inversion followed by a change of the local unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection

open Selection.Letter.Period.Magnetic.Print (Character)

variable {J : Type} [CommRing J] {χ : ℝ → J} {d x s : ℝ} {p : J}

def multiplier (χ : ℝ → J) (d x s : ℝ) : J :=
  χ x * χ ((d^2)⁻¹) * χ s⁻¹

theorem restore (h : Character χ) (hs : 0 < s) :
    multiplier χ d x s * χ s = χ x * χ ((d^2)⁻¹) := by
  rw [multiplier,mul_assoc _ (χ s⁻¹),h.inv hs,mul_one]

theorem ratio_pair (h : Character χ) (hs : 0 < s) (hd : 0 < d)
    (hp : χ d ^ 2 * p = χ x * χ s) :
    multiplier χ d x s * (χ s * χ s) = p := by
  rw [← mul_assoc,restore h hs]
  apply ((h.unit hd).pow 2).mul_left_cancel
  rw [hp,← h.pow hd 2]
  calc
    _ = (χ ((d^2)⁻¹) * χ (d^2)) * (χ x * χ s) := by ring
    _ = _ := by rw [h.inv (pow_pos hd _),one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
