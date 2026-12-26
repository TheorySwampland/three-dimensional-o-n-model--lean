module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare.Law

/-! One set of marginal charges pays for both the integrated differential
cost of the segment and its weighted thermal loss at every positive scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare

open MeasureTheory Set
open Transport (energy)
open Heat (weightedLoss)
open Coordinate (clip scale)
open Five.Differential (debit)

namespace Input

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (A : Input V E)

theorem debit_bound :
    Integrable (debit A.c A.π) A.π ∧
      (∫ z, debit A.c A.π z ∂A.π) ≤ 3 * score A.D * A.total := by
  have := A.left.prob A.box
  have := A.right.prob A.box
  obtain ⟨a,b,hb,hJ⟩ := A.slope_bound
  obtain ⟨hi,he⟩ := Differential.budget A.box.pos A.law_left A.law_right
    A.slope_left A.slope_right A.cost hb.nonneg hb.left hb.right hb.bound hJ
    A.opt.toIsPlan A.order A.regular
  refine ⟨hi,he.trans ?_⟩
  change 2 * (score A.D * A.k) * A.trialCost + score A.D * A.total ≤ _
  linarith only [mul_le_mul_of_nonneg_left A.trial_weight (score_pos A.D).le]

theorem curve :
    IntervalIntegrable (energy A.c A.π) volume 0 1 ∧
      (∫ s in (0:ℝ)..1, energy A.c A.π s) ≤ A.amount := by
  have := A.plan_prob
  obtain ⟨hi,hb⟩ := A.debit_bound
  obtain ⟨hc,he⟩ := A.regular.energy_le A.cost.toSmooth A.cost.curvature hi
  exact ⟨hc, (he.trans hb).trans
    (mul_le_mul_of_nonneg_right (coefficient_energy _) A.total_nonneg)⟩

theorem thermal (σ : ℝ) (hσ : 0 < σ) :
    (∫ s in (0:ℝ)..1, weightedLoss A.π (clip A.b ∘ A.d) A.c σ s) ≤ σ^2 * A.amount := by
  have := A.left.prob A.box
  have := A.right.prob A.box
  obtain ⟨a,b,hb,hJ⟩ := A.slope_bound
  have he := Heat.thermal_clip (A.pos.trans_le A.lower) A.box.pos A.law_left A.law_right
    A.cross A.slope_left A.slope_right A.cost hb hJ A.opt hσ
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  change (4 * (score A.D * A.k) + 4 * scale A.b ^ 2) * A.trialCost +
    2 * (score A.D * A.total) ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (coefficient_thermal A.D) A.total_nonneg)
  linarith only [A.trial_scale, mul_le_mul_of_nonneg_left A.trial_weight (score_pos A.D).le]

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare
end
