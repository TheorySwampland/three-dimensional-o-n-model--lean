module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Bins
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Diagonal

/-! The first and second moments of the spectral widths from the fourth-power tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L) (q : Control d u h M z t L)
include q

theorem Bins.width_pos (i : I) : 0 < b.width i :=
  (div_pos q.Mpos (pow_pos q.Lpos _)).trans_le (b.lower _ (b.mem i))

theorem Bins.first_le : b.w 0 ≤ M := by
  exact b.first.trans (div_le_self q.Mpos.le (one_le_pow₀ q.one))

theorem Bins.width_typical (i : I) (hi : b.Typical i) : b.width i ≤ M := by
  rw [Bins.width, hi.2.2]
  exact b.first_le q

theorem Bins.power_ge (i : I) (hi : M < b.width i) : b.power i = b.width i ^ 4 := by
  have he : b.bin i ≠ 0 := by
    intro he
    rw [Bins.width, he] at hi
    exact hi.not_ge (b.first_le q)
  rw [Bins.power, ite_eq_right he]

theorem Bins.width_le (i : I) : b.width i ≤ M + b.power i / M ^ 3 := by
  have hm := q.Mpos
  have hp := b.power_nonneg i
  rcases le_or_gt (b.width i) M with hi | hi
  · exact hi.trans (le_add_of_nonneg_right (by positivity))
  rw [b.power_ge q i hi]
  apply le_add_of_nonneg_of_le hm.le
  rw [le_div_iff₀ (pow_pos hm _)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hi.le 3)
    (b.width_pos q i).le).trans_eq (by ring)

theorem Bins.width_sq (i : I) : b.width i ^ 2 ≤ M ^ 2 + b.power i / M ^ 2 := by
  have hm := q.Mpos
  have hp := b.power_nonneg i
  rcases le_or_gt (b.width i) M with hi | hi
  · exact (pow_le_pow_left₀ (b.width_pos q i).le hi 2).trans
      (le_add_of_nonneg_right (by positivity))
  rw [b.power_ge q i hi]
  refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg M))
  rw [le_div_iff₀ (pow_pos hm _)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hi.le 2)
    (sq_nonneg (b.width i))).trans_eq (by ring)

theorem Bins.width_sum {E : ℝ} (he : ∑ i, b.power i ≤ E) :
    ∑ i, b.width i ≤ M * (Fintype.card I + E / M ^ 4) := by
  have hm := q.Mpos
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => b.width_le q i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_div]
  refine (add_le_add_right (div_le_div_of_nonneg_right he (pow_pos hm 3).le) _).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
