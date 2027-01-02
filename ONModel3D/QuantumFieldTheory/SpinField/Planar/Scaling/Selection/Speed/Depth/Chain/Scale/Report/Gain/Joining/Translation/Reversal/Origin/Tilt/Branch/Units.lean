module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Branch.Indexed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Estimate
import Mathlib.Tactic.Ring

/-! Move the common panel charge into the chart denominator during the product estimate, then pull it out of the comparison. Neither measured denominator varies with the activated subset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch

open Finset
open scoped Classical

variable {B H a b β p q : ℝ} {R V X : Finset Site}
    {f f₀ g g₀ : Finset Site → ℝ}

theorem units {x c t : ℝ} (hc : 0 < c) :
    |x / (q*c)| ≤ t ↔ |x / q| ≤ c*t := by
  rw [← div_div,abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm t]

theorem determinant_cost (hB : 0 < B) (hβ : 1 ≤ β)
    (hf : ∀ X ⊆ V \ R, ∀ Y ⊆ X, |difference f (V \ X) Y / p| ≤ 2^X.card * a^Y.card)
    (hf₀ : ∀ X ⊆ V \ R, ∀ Y ⊆ X, |difference f₀ (V \ X) Y / p| ≤ 2^X.card * a^Y.card)
    (hg : IndexedPaid g H V R q B β b) (hg₀ : IndexedPaid g₀ H V R q B β b) :
    IndexedPaid (determinant f f₀ g g₀) H V R (p*q) (2*B) β (2*(a+b)) := by
  intro U hu hr hl X hx
  have hv : X ⊆ V \ R := fun _ h =>
    mem_sdiff.mpr ⟨hu (mem_sdiff.mp (hx h)).1,(mem_sdiff.mp (hx h)).2⟩
  have hc : 0 < B * β^U.card := mul_pos hB (pow_pos (zero_lt_one.trans_le hβ) _)
  rw [show 2*B*β^U.card * (2*(a+b))^X.card =
    (B*β^U.card) * (2*(2*(a+b))^X.card) from by ring,← units hc,mul_assoc]
  exact determinant_bound (hv.trans sdiff_subset) (hf X hv) (hf₀ X hv)
    (fun Y hy => (units hc).mpr (hg U hu hr hl Y (hy.trans hx)))
    (fun Y hy => (units hc).mpr (hg₀ U hu hr hl Y (hy.trans hx)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Branch
end
