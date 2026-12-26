module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Rate
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Budget
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Scale

/-! The conditional allowance for the comparison at a fixed table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Expense

open MeasureTheory Outer Schedule

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {P : Table N V E} {D C F t : ℝ}

def amount (P : Table N V E) (F D t : ℝ) (d : V → ℝ) : ℝ :=
  F * size t ^ 6 * (P.second D t d / cutoff t ^ 2 +
    Charge.budget P.u P.v P.J P.s d 1.9999 (√t) (factor t) (level t) +
    √t * Fintype.card V)

theorem amount_nonneg (h : Network P.u P.v P.J D) (hF : 0 ≤ F)
    (ht : 0 < t) (ht' : t ≤ 1) (hK : D ^ 2 / 2 ≤ (level t : ℝ))
    {d : V → ℝ} (hd : Split.Box d) : 0 ≤ amount P F D t d := by
  have hB := Charge.budget_nonneg h P.s hd (by norm_num : (1 : ℝ) < 1.9999)
    (by norm_num) (Real.sqrt_pos.mpr ht) (Real.sqrt_le_one.mpr ht') (factor_one ht ht') hK
  exact mul_nonneg (mul_nonneg hF (by positivity)) (add_nonneg
    (add_nonneg (div_nonneg (P.second_nonneg h.nonneg ht hd) (sq_nonneg _)) hB) (by positivity))

def coefficient (D C : ℝ) := 4 * D + 4096 * (2 * C + 2 * D) + 2 * (C + 2 * D)

theorem coefficient_nonneg (hD : 0 ≤ D) (hC : 0 ≤ C) : 0 ≤ coefficient D C := by
  unfold coefficient
  positivity

theorem mean_second (h : Network P.u P.v P.J D) (ht : 0 < t) (ht' : t ≤ 1)
    (hs : ∀ e, |P.s e| ≤ t) (hP : P.Test C t) :
    (∫ η, P.second D t (P.total η) ∂P.γ) / cutoff t ^ 2 ≤
      coefficient D C * t ^ (0.40013 : ℝ) * Fintype.card V := by
  rw [div_le_iff₀ (sq_pos_of_pos (cutoff_pos ht))]
  refine (hP.second h ht ht' hs).trans_eq ?_
  rw [scale_rate ht, coefficient]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Expense
end
