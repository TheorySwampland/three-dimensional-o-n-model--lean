module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Heat

/-! The first trace controls summability. Each successive trace controls a single normalized moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set Filter

variable {N d L : ℕ+} {β ρ c lead : ℝ} {R : Action N d} {p : Option Momentum}
variable {u v A M ε : ℝ}

theorem finite_weight (h : TraceEstimate β ρ lead c L R p 1 ε) :
    Summable (actual β ρ lead c L R p).weight ∧ Summable (model R p).weight := by
  obtain ⟨_,a,y,ha,hy,_⟩ := h
  unfold Series.weight
  constructor
  · simpa only [pow_one] using (actual_power ρ c ha).summable
  simpa only [pow_one] using (model_power hy).summable

theorem moment_error {k : ℕ} (h : TraceEstimate β ρ lead c L R p (k+1) ε) :
    |(actual β ρ lead c L R p).moment k - (model R p).moment k| <
      Real.exp (((k+1 : ℕ) : ℝ) * shift ρ c L) * ε := by
  obtain ⟨_,a,y,ha,hy,hh⟩ := h
  rw [Series.moment_eq, Series.moment_eq, (actual_power ρ c ha).tsum_eq, (model_power hy).tsum_eq]
  rw [neg_mul] at hh
  exact scale_error hh

theorem moment_le (hA : shift ρ c L ≤ A) {k : ℕ} (hε : 0 < ε)
    (h : TraceEstimate β ρ lead c L R p (k+1)
      (ε / Real.exp (((k+1 : ℕ) : ℝ) * A))) :
    |(actual β ρ lead c L R p).moment k - (model R p).moment k| ≤ ε := by
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hA
    (Nat.cast_nonneg (α := ℝ) (k+1)))
  refine (moment_error h).le.trans ((mul_le_mul_of_nonneg_right he ?_).trans_eq ?_)
  · exact div_nonneg hε.le (Real.exp_pos _).le
  exact mul_div_cancel₀ _ (Real.exp_pos _).ne'

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
