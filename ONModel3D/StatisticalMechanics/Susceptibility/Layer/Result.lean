module

public import ONModel3D.StatisticalMechanics.Susceptibility.Layer.Bound
public import ONModel3D.StatisticalMechanics.Susceptibility.Plate.Result

/-! The profile is chosen before the retained set. Its cost at the
two endpoints and the bound for every retained set share one constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Layer

open Finset Filter
open QuantumFieldTheory.SpinField
open NonGaussian.Bridge.Prediction (Side)
open Critical (pointDecayConstant)
open Planar.IntegerCharge.Growth.Stop (sink)

theorem cost_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∃ p : Site → ℝ, 0 ≤ p ∧
    (∑ x ∈ box (2*R), p x * (Mask.G x + Mask.G (x - sink R))) ≤
      C * Mask.density R * (1 + Real.log R) ∧
    ∀ S : Finset Site, Mask.cost R S ≤
      C * (Mask.density R ^ 2 * Moment.X R + Mask.amplitude R ^ 2 * Mask.retained R p S) := by
  obtain ⟨B, hB, hplate⟩ := Plate.exists_weight
  let A := pointDecayConstant ^ 2 + 6 * factor B
  let D := (Fintype.card Side : ℝ) * A
  refine ⟨max B D, hB.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hplate, eventually_ge_atTop 16] with R h hR
  obtain ⟨p, hp, hcost, hw⟩ := h
  refine ⟨p, hp, hcost.trans ?_, fun S => ?_⟩
  · have hl : 0 ≤ Real.log (R:ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (density_nonneg R))
      (add_nonneg zero_le_one hl)
  calc
    _ ≤ ∑ _e : Side, A * total R p S :=
      sum_le_sum fun e _ => face hR hp hB.le hw S e
    _ = D * total R p S := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
      ((sq_nonneg _).trans (total_lower R hp S))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Layer
end
