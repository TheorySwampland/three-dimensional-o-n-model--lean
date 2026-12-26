module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare.Heat

/-! The same scale pays for the number of exceptional coordinates and for
the part of the displacement near the two faces of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare

open MeasureTheory
open Amplify (bad edge)

namespace Input

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (A : Input V E)

theorem count_le :
    (∫ z, ((bad A.h z).card : ℝ) ∂A.π) ≤ A.amount := by
  obtain ⟨hi,hb⟩ := A.debit_bound
  have he := (Classical.choose_spec (Charge.exception A.D power power_gt power_lt)).2
    A.net A.s₀ A.box A.radius_pos A.radius_one A.cut A.cut_one A.ge A.degree A.ratio A.opt A.order hi
  simp only [Amplify.card_bad]
  refine he.trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (coefficient_count A.D) A.total_nonneg))
  change 8 / A.h ^ 2 * A.trialCost + count A.D *
      (∫ z, Differential.debit A.c A.π z ∂A.π) + count A.D * Charge.poly A.K * A.budget ≤ _
  have ht : 8 / A.h ^ 2 * A.trialCost ≤ 8 * A.total := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left A.trial_div (by norm_num)
  have hc := (count_pos A.D).le
  linarith only [ht, mul_le_mul_of_nonneg_left hb hc, mul_le_mul_of_nonneg_left A.budget_le hc]

theorem edge_le : (∫ z, edge A.b A.d z ∂A.π) ≤ A.amount := by
  have he := (Classical.choose_spec (Budget.edge A.D)).2 A.net A.s₀ A.box
    A.opt.toIsPlan A.K power_gt.le A.radius_pos A.radius_one (A.pos.le.trans A.lower)
    A.ge A.face
  refine he.trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left A.boundary_le (boundary_pos A.D).le).trans
    (mul_le_mul_of_nonneg_right (coefficient_boundary A.D) A.total_nonneg)

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare
end
