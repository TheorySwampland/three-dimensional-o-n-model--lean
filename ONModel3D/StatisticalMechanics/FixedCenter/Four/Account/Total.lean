module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Budget

/-! Average over the coin tape and regroup each slot by its visit and
physical site. The normalization then matches the stage expense exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account

open MeasureTheory LeeYang PhaseDiagram Moderate Moderate.Sweep Scan Trial
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped Classical

variable {N : ℕ+} {k R m : ℕ}
local notation "T" => DyadicTorus k

namespace Setup
variable (B : Setup N k R m)

open Finset

theorem sum_avg (F : Precise.Table T (R+1) N) :
    (∑ ω : Tape T (R+1), pathMass B.P.p ω * ∑ x, mean B.H (F x ω)) =
      Fintype.card T * Precise.avg B.H B.P F := by
  rw [Precise.avg, mul_inv_cancel_left₀ (by positivity : (Fintype.card T:ℝ) ≠ 0)]
  simp only [mul_sum]
  exact sum_comm

theorem sum_paid (j : Fin (R+1)) :
    (∑ ω : Tape T (R+1), pathMass B.P.p ω * ∑ x, B.charge ω (B.P.atSite j x)) =
      Fintype.card T * Stage.cost B.hab B.H B.P j B.c B.h := by
  simp only [charge, stage_atSite, Plan.site_atSite, sum_add_distrib, ← mul_sum, mul_add]
  rw [Stage.cost, mul_add, mul_left_comm (Fintype.card T : ℝ) (B.h / B.P.p j),
    ← B.sum_avg, ← B.sum_avg]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sum_tape :
    (∑ ω : Tape T (R+1), pathMass B.P.p ω * ((∑ i, B.charge ω i) + B.pendingSum ω)) =
      Fintype.card T * Stage.expense B.hab B.H B.P B.c B.h := by
  simp only [mul_add, sum_add_distrib]
  rw [Stage.expense, mul_add]
  apply congrArg₂ (· + ·)
  · simp_rw [sum_slots B.P (B.charge _), mul_sum]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => B.sum_paid j
  · exact B.sum_avg (Stage.pending B.hab B.H B.P (Fin.last R))

theorem fee_le :
    B.test.fee B.D B.h Site.constant ≤
      B.factorCost * (Fintype.card T * Stage.expense B.hab B.H B.P B.c B.h) := by
  rw [← B.sum_tape, Test.fee, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm B.factorCost]
  exact mul_le_mul_of_nonneg_left (B.budget_le ω)
    (pathMass_nonneg (fun j => (B.valid.1 j).le) B.valid.2.1 ω)

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account
end
