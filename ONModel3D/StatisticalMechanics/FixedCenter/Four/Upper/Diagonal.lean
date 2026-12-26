module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Joint

/-! The sampled diagonal. Very small conditional magnetizations are paid from the atypical mass, with no inverse power of the local magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


theorem atypical_nonneg (M x : ℝ) : 0 ≤ atypical M x := by
  unfold atypical
  split <;> positivity

theorem tail_nonneg {I : Type} [Fintype I] (M : ℝ) (x : I → ℝ) : 0 ≤ tail M x :=
  Finset.sum_nonneg fun i _ => atypical_nonneg M (x i)

theorem tiny_pay {M x z : ℝ} (hm : 0 < M) (hx : x < M / 2) (hz : 0 ≤ z) :
    M * z ≤ z / M * atypical M x := by
  rw [atypical, ite_eq_right (by exact fun he => hx.not_ge he.1)]
  exact (show M * z = z / M * M ^ 2 by field_simp).trans_le
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg x)) (div_nonneg hz hm.le))

variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (q : Control d u h M z t L)
include q

theorem Control.diagonal_linear (i : I) {r : ℝ} (hi : d.x i ≤ r) (hr : t * L ≤ r) :
    t * d.D i ≤ 3 * L ^ 3 * (r + d.ε i) := by
  obtain ⟨b, _, hu, hd, _⟩ := q.sample.diag i
  have hx := (q.basic.x_nonneg i).trans hi
  have he := q.sample.eps_nonneg i
  have hl := q.one
  have hb : b ≤ 3 * L * (r + d.ε i) := by
    linarith only [hu, mul_le_mul_of_nonneg_left (add_le_add hi hr) q.Lpos.le,
      le_mul_of_one_le_left he hl, mul_nonneg q.Lpos.le hx, he]
  refine hd.trans ((mul_le_mul_of_nonneg_left hb q.Lpos.le).trans ?_)
  rw [← mul_assoc, show L * (3 * L) = 3 * L ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hl (by decide : (2 : ℕ) ≤ 3)) (by norm_num)) (by positivity)

theorem Control.diagonal_large (i : I) (hi : z ≤ d.x i) :
    t * d.D i ≤ 9 * L ^ 3 * (t / d.x i ^ 2 + d.ε i) := by
  have hx := q.zpos.trans_le hi
  have he := q.sample.eps_nonneg i
  have hl := q.one
  have ht := q.tpos
  have hs := q.tiny.trans (q.cube.trans hi)
  rcases le_total (d.x i) (d.ε i) with h₁ | h₁
  · refine (q.diagonal_linear i h₁ (hs.trans h₁)).trans ?_
    linarith only [show 0 ≤ L ^ 3 * d.ε i by positivity,
      show 0 ≤ L ^ 3 * (t / d.x i ^ 2) by positivity]
  obtain ⟨b, hb, hu, _, ha⟩ := q.sample.diag i
  have hb₁ : b ≤ 3 * L * d.x i := by
    linarith only [hu, h₁, mul_le_mul_of_nonneg_left hs q.Lpos.le,
      le_mul_of_one_le_left hx.le hl]
  have hd : d.D i * d.x i ^ 4 ≤ 9 * L ^ 3 * d.x i ^ 2 :=
    (mul_le_mul_of_nonneg_left (q.basic.A_lower i) (q.sample.diag_nonneg i)).trans
      (ha.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hb₁ 2) q.Lpos.le).trans_eq
        (by ring)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he)
    (by positivity : 0 ≤ 9 * L ^ 3))
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hx 2)]
  apply le_of_mul_le_mul_right _ (pow_pos hx 2)
  linarith only [mul_le_mul_of_nonneg_left hd ht.le]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
