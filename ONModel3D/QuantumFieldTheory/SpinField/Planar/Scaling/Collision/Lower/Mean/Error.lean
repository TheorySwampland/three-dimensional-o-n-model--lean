module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Definition

/-! A common error bound passes to the finite average. An exceptional
diagonal term contributes only its own error divided by the cardinality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

variable {B : Finset ℝ} {f : ℝ → ℝ} {c ε C s : ℝ}

private theorem error_sum (hB : 0 < B.card) :
    |mean B f - c| ≤ (∑ r ∈ B, |f r - c|) / B.card := by
  have hn : 0 < (B.card : ℝ) := Nat.cast_pos.mpr hB
  have he : mean B f - c = (∑ r ∈ B, (f r - c)) / B.card := by
    rw [mean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hn.ne']
  rw [he, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn.le

theorem mean_close (hB : 0 < B.card) (hf : ∀ r ∈ B, |f r - c| ≤ ε) :
    |mean B f - c| ≤ ε := by
  refine (error_sum hB).trans ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr hB), mul_comm ε, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ hf

theorem mean_close_except (hs : s ∈ B) (hε : 0 ≤ ε) (hd : |f s| ≤ C)
    (hf : ∀ r ∈ B, r ≠ s → |f r - c| ≤ ε) :
    |mean B f - c| ≤ ε + (C + |c|) / B.card := by
  have hB := Finset.card_pos.mpr ⟨s, hs⟩
  have hn : 0 < (B.card : ℝ) := Nat.cast_pos.mpr hB
  refine (error_sum hB).trans ?_
  rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  calc
    _ ≤ ∑ r ∈ B, (ε + if r = s then C + |c| else 0) := by
      refine Finset.sum_le_sum fun r hr => ?_
      by_cases he : r = s
      · subst r
        rw [ite_eq_left rfl]
        exact (abs_sub _ _).trans ((add_le_add hd le_rfl).trans (le_add_of_nonneg_left hε))
      rw [ite_eq_right he, add_zero]
      exact hf r hr he
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq',
        ite_eq_left hs, mul_comm ε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
