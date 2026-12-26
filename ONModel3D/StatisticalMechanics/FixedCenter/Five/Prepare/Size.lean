module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare.Constant
import Mathlib.Tactic.Positivity

/-! The common budget bounds the initial trial cost at both spatial scales,
the sitewise slope budget, and the elementary volume floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare

open MeasureTheory Set

namespace Input

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (A : Input V E)

def amount : ℝ := coefficient A.D * A.total

theorem small_one : A.t ≤ 1 := A.lower.trans A.upper

theorem cut_one : A.h ≤ 1 := A.width.trans A.upper

theorem radius_pos : 0 < A.radius := Real.sqrt_pos.mpr A.pos

theorem radius_one : A.radius ≤ 1 := Real.sqrt_le_one.mpr A.small_one

theorem budget_nonneg : 0 ≤ A.budget :=
  Charge.budget_nonneg A.net A.s₀ A.box power_gt power_lt A.radius_pos A.radius_one A.ge A.degree

theorem sum_nonneg : 0 ≤ A.sum :=
  add_nonneg (add_nonneg A.nonneg A.budget_nonneg) (mul_nonneg A.radius_pos.le (Nat.cast_nonneg _))

theorem total_nonneg : 0 ≤ A.total :=
  mul_nonneg (Charge.poly_pos _).le A.sum_nonneg

theorem sum_le : A.sum ≤ A.total := le_mul_of_one_le_left A.sum_nonneg (Charge.poly_ge _)

theorem total_le : A.total ≤ A.amount :=
  le_mul_of_one_le_left A.total_nonneg (coefficient_one _)

theorem first_le : A.X ≤ A.total :=
  ((le_add_of_nonneg_right A.budget_nonneg).trans (le_add_of_nonneg_right
    (mul_nonneg A.radius_pos.le (Nat.cast_nonneg (Fintype.card V))))).trans A.sum_le

theorem budget_le : Charge.poly A.K * A.budget ≤ A.total :=
  mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left A.nonneg).trans
    (le_add_of_nonneg_right (mul_nonneg A.radius_pos.le (Nat.cast_nonneg _)))) (Charge.poly_pos _).le

theorem floor : A.t * Fintype.card V ≤ A.amount := by
  have ht : A.t ≤ A.radius :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right A.pos.le A.small_one)
  exact ((mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_left (add_nonneg A.nonneg A.budget_nonneg))).trans (A.sum_le.trans A.total_le)

theorem trial_le : A.trialCost ≤ A.h ^ 2 * A.amount :=
  A.trial.trans (mul_le_mul_of_nonneg_left (A.first_le.trans A.total_le) (sq_nonneg _))

theorem trial_div : A.trialCost / A.h ^ 2 ≤ A.total :=
  (div_le_iff₀ (pow_pos A.cut 2)).mpr
    (A.trial.trans ((mul_le_mul_of_nonneg_left A.first_le (sq_nonneg _)).trans_eq (mul_comm _ _)))

theorem trial_weight : A.k * A.trialCost ≤ A.total := by
  refine (mul_le_mul_of_nonneg_left A.trial (zero_le_one.trans A.ge)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_of_le_one_left A.nonneg A.price).trans A.first_le

theorem trial_scale : Coordinate.scale A.b ^ 2 * A.trialCost ≤
    (2 * Coordinate.bound) ^ 2 * A.total := by
  have hb := A.pos.trans_le A.lower
  have ht : A.trialCost ≤ A.b ^ 2 * A.total :=
    A.trial.trans (mul_le_mul (pow_le_pow_left₀ A.cut.le A.width 2)
      A.first_le A.nonneg (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq ?_
  rw [Coordinate.scale, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hb 2).ne']

theorem boundary_le :
    (1 + (A.K : ℝ)) ^ 4 * (A.budget + A.radius * Fintype.card V) ≤ A.total := by
  have h1 : (1 + (A.K : ℝ)) ^ 4 ≤ Charge.poly A.K :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by decide : 4 ≤ 6)
  have h2 : A.budget + A.radius * Fintype.card V ≤ A.sum :=
    add_le_add (le_add_of_nonneg_left A.nonneg) le_rfl
  exact mul_le_mul h1 h2
    (add_nonneg A.budget_nonneg (mul_nonneg A.radius_pos.le (Nat.cast_nonneg _))) (Charge.poly_pos _).le

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare
end
