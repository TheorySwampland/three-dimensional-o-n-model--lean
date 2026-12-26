module

public import ONModel3D.StatisticalMechanics.Susceptibility.Scale.Average
public import ONModel3D.StatisticalMechanics.Susceptibility.Scale.Interval

/-! Select one dyadic scale by averaging the time-window bound of
disorder/slice.md (7) over the interval used in disorder/gap.md (10).
The squared tail estimate holds simultaneously at every positive scale. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Scale

open Filter Finset

variable {G : Site → ℝ} {C s : ℝ}

theorem Input.exists_scale (h : Input G C s) (hs : 100 ≤ Real.log s) :
    ∃ n : ℕ, 2 ≤ n ∧ s ^ (24/25 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ s ^ (49/50 : ℝ) ∧
      J n G ≤ 237600 * C * s / Real.log s := by
  have hl : 0 < Real.log s := by linarith
  have hp : 0 < s := lt_of_not_ge fun he => hl.not_ge
    (Real.log_nonpos h.mass_nonneg (he.trans zero_le_one))
  obtain ⟨a, b, hab, hc, hj⟩ := dyadic_interval hp hs
  have hsum := h.sum_J_le hab.le
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (h.nonneg _)).trans (h.axis_sum 0)) hp
  have hbound : ∑ j ∈ Ico a b, J (2 ^ j) G ≤
      ∑ _j ∈ Ico a b, 237600 * C * s / Real.log s := by
    rw [sum_const, nsmul_eq_mul]
    refine hsum.trans ?_
    calc
      2376 * C * s = Real.log s / 100 * (237600 * C * s / Real.log s) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  obtain ⟨j, hj', hJ⟩ := exists_le_of_sum_le (nonempty_Ico.mpr hab) hbound
  obtain ⟨hn, hn₁, hn₂⟩ := hj j hj'
  refine ⟨2 ^ j, hn, ?_, ?_, hJ⟩
  · simpa using hn₁
  simpa using hn₂

theorem selection (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ s : ℝ in atTop, ∀ {G : Site → ℝ}, Input G C s →
      ∃ n : ℕ, 2 ≤ n ∧ s ^ (24/25 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ s ^ (49/50 : ℝ) ∧
        J n G ≤ D * s / Real.log s := by
  refine ⟨237600 * C, by positivity, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 100] with s hs G h
  exact h.exists_scale hs

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Scale
