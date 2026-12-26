module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Diagonal

/-! Summation of the diagonal estimate over sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (q : Control d u h M z t L)
include q

theorem Control.diagonal_cost (i : I) :
    ∃ r : ℝ, t * d.D i ≤ 9 * L ^ 3 * (r + d.ε i) ∧
      M * r ≤ 4 * (t / M + z / M * atypical M (d.x i)) := by
  have ht := q.tpos
  have hm := q.Mpos
  have hz := q.zpos
  have hl := q.Lpos
  have he := q.sample.eps_nonneg i
  have ha := atypical_nonneg M (d.x i)
  have h₀ : M * z ≤ 4 * (t / M + z / M * atypical M (d.x i)) ∨ M / 2 ≤ d.x i := by
    by_cases hi : d.x i < M / 2
    · exact Or.inl (by linarith only [tiny_pay hm hi hz.le,
        show 0 ≤ M * z by positivity, show 0 ≤ t / M by positivity])
    exact Or.inr (le_of_not_gt hi)
  by_cases hi : d.x i < z
  · refine ⟨z, (q.diagonal_linear i hi.le (q.tiny.trans q.cube)).trans ?_,
      h₀.resolve_right (not_le_of_gt (hi.trans_le q.zsmall))⟩
    gcongr
    norm_num
  have hzi := le_of_not_gt hi
  refine ⟨t / d.x i ^ 2, q.diagonal_large i hzi, ?_⟩
  rcases h₀ with h₀ | h₀
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hm.le) h₀
    rw [div_le_iff₀ (pow_pos (hz.trans_le hzi) 2)]
    exact q.tle.trans ((show z ^ 3 = z * z ^ 2 by ring).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hzi 2) hz.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (by positivity : 0 ≤ z / M * atypical M (d.x i))) (by norm_num : (0 : ℝ) ≤ 4))
  have hx := hz.trans_le hzi
  field_simp
  linarith only [pow_le_pow_left₀ (by positivity) h₀ 2]

theorem Control.diagonal (i : I) :
    M * (t * d.D i) ≤ 36 * L ^ 3 * (t / M + z / M * atypical M (d.x i) + d.ε i) := by
  obtain ⟨r, h₁, h₂⟩ := q.diagonal_cost i
  have he := q.sample.eps_nonneg i
  have hl := q.Lpos
  have h₃ : M * (r + d.ε i) ≤ 4 * (t / M + z / M * atypical M (d.x i) + d.ε i) := by
    linarith only [h₂, he, mul_le_of_le_one_left he q.Mle]
  refine (mul_le_mul_of_nonneg_left h₁ q.Mpos.le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 9 * L ^ 3)).trans_eq (by ring)

theorem Control.diagonal_sum :
    M * (t * ∑ i, d.D i) ≤ 36 * L ^ 3 *
      (Fintype.card I * (t / M) + z / M * tail M d.x + ∑ i, d.ε i) := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => q.diagonal i
  simpa only [tail, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using h₁

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
