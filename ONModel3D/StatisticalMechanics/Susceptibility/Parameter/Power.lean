module

public import ONModel3D.StatisticalMechanics.Susceptibility.Parameter.Definition

/-! Power identities and comparisons for the auxiliary field. The common
target for the two far contributions is `v² s³ ε³`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Parameter

variable {s : ℝ} {n : ℕ}

theorem ε_pos (hs : 0 < s) : 0 < ε s := Real.rpow_pos_of_pos hs _

theorem v_pos (hs : 0 < s) : 0 < v s := Real.rpow_pos_of_pos hs _

theorem v_le (hs : 1 ≤ s) : v s ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num : (-19/10 : ℝ) ≤ 0)

theorem ε_eq (hs : 0 ≤ s) : ε s = (s ^ (1/100 : ℝ))⁻¹ := by
  rw [ε, neg_div, Real.rpow_neg hs]

theorem δ_eq (hs : 0 < s) : δ s = ε s ^ 8 := by
  have hv : v s * s = s ^ (-9/10 : ℝ) := by
    rw [v, show (-9/10 : ℝ) = -19/10 + 1 by norm_num, Real.rpow_add hs, Real.rpow_one]
  rw [δ, hv, ← Real.rpow_mul hs.le, ε, ← Real.rpow_mul_natCast hs.le, mul_comm s,
    show (-1/100 : ℝ) * (↑(8 : ℕ) : ℝ) = (-9/10) * (6/5) + 1 by norm_num,
    Real.rpow_add hs, Real.rpow_one]

theorem upper_eq (hs : 0 < s) : s ^ (49/50 : ℝ) = s * ε s ^ 2 := by
  rw [ε, ← Real.rpow_mul_natCast hs.le,
    show (49/50 : ℝ) = 1 + (-1/100) * (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_add hs,
    Real.rpow_one]

theorem v_mass_le (hs : 1 ≤ s) : s ^ (11/3 : ℝ) * v s ^ 2 ≤ 1 := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  rw [v, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
  exact Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num)

theorem tail_le (hs : 1 ≤ s) (hn : s ^ (24/25 : ℝ) ≤ (n : ℝ)) :
    s ^ 2 / (n : ℝ) ^ 3 ≤ v s ^ 2 * s ^ 3 * ε s ^ 3 := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  have ha := Real.rpow_pos_of_pos hp (24/25 : ℝ)
  have he := ε_pos hp
  rw [div_le_iff₀ (pow_pos (ha.trans_le hn) _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hn 3) (by positivity))
  rw [v, ε, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast s 3, ← Real.rpow_natCast s 2,
    ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)

theorem loss_div_le (hs : 0 < s) (he : ε s ≤ 1) : δ s / ε s ^ 2 ≤ ε s ^ 3 := by
  have hp := ε_pos hs
  rw [δ_eq hs, div_le_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_of_le_one hp.le he (by decide)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Parameter
end
