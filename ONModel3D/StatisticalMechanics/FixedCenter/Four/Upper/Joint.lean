module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Control

/-! Majorants before applying the spectral tests. The cutoff ensures that the perturbation contributes at most the unperturbed second harmonic to the row sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (q : Control d u h M z t L)
include q

theorem Control.base_minor (i j : I) : base d i j * d.A i ≤ 2 * d.x i * d.H i j := by
  have hx := q.basic.x_nonneg i
  have hh := q.basic.H_nonneg i j
  rcases (q.basic.B_nonneg i j).eq_or_lt with hb | hb
  · rw [base, ← hb, div_zero, zero_mul]
    positivity
  rw [base, div_mul_eq_mul_div, div_le_iff₀ hb]
  have h₁ := (mul_le_mul_of_nonneg_left (q.basic.H_le i j)
    (q.basic.A_nonneg i)).trans (q.basic.B_minor i j)
  exact (show d.H i j ^ 2 * d.A i = d.A i * d.H i j * d.H i j by ring).trans_le
    ((mul_le_mul_of_nonneg_right h₁ hh).trans_eq (by ring))

theorem Control.base_sum (i : I) : h * ∑ j, base d i j ≤ 2 * d.x i := by
  rcases (q.basic.x_nonneg i).eq_or_lt with hi | hi
  · have he (j : I) : d.H i j = 0 := le_antisymm
      ((q.basic.H_upper i j).trans_eq (by rw [← hi, mul_zero, zero_mul]))
      (q.basic.H_nonneg i j)
    simp [base, he, ← hi]
  apply le_of_mul_le_mul_right _ ((pow_pos hi 4).trans_le (q.basic.A_lower i))
  rw [mul_assoc, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => q.base_minor i j) q.hpos.le).trans_eq ?_
  rw [← Finset.mul_sum, mul_left_comm, q.Hsum i]

theorem Control.charge_sum (i : I) :
    h * ∑ j, charge d t L i j ≤ 3 * L * d.x i := by
  have h₁ := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      min_le_right (joint d t L i j ^ 2 / d.B i j) (base d i j + L * d.K i j))
    q.hpos.le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_left_comm h L, q.Ksum i] at h₁
  exact h₁.trans (by linarith only [q.base_sum i,
    le_mul_of_one_le_left (q.basic.x_nonneg i) q.one])

theorem Control.charge_cut (i j : I) (hi : z ≤ d.x i) :
    charge d t L i j ≤ 5 * L / z ^ 2 * d.K i j := by
  have hx := q.zpos.trans_le hi
  have hk := q.basic.K_nonneg i j
  have h₁ : base d i j * d.x i ^ 4 ≤ 4 * d.x i ^ 2 * d.K i j :=
    (mul_le_mul_of_nonneg_left (q.basic.A_lower i) (q.base_nonneg i j)).trans
    ((q.base_minor i j).trans ((mul_le_mul_of_nonneg_left (q.basic.H_upper i j)
      (by positivity : 0 ≤ 2 * d.x i)).trans_eq (by ring)))
  have h₂ : base d i j * z ^ 2 ≤ 4 * d.K i j := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.zpos.le hi 2)
      (q.base_nonneg i j)).trans ?_
    apply le_of_mul_le_mul_right _ (pow_pos hx 2)
    linarith only [h₁]
  refine (min_le_right _ _).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos q.zpos 2)]
  have hL := q.Lpos
  linarith only [h₂, le_mul_of_one_le_left hk q.one,
    mul_le_mul_of_nonneg_left (pow_le_one₀ q.zpos.le q.zle (n := 2))
      (show 0 ≤ L * d.K i j by positivity)]

theorem Control.joint_le (i j : I) (hi : z ≤ d.x i) :
    joint d t L i j ≤ 3 * d.x i * d.K i j := by
  unfold joint
  linarith only [q.basic.H_upper i j, mul_le_mul_of_nonneg_right
    (q.tiny.trans (q.cube.trans hi)) (q.basic.K_nonneg i j)]

theorem Control.joint_sum (i : I) (hi : z ≤ d.x i) :
    h * ∑ j, joint d t L i j ≤ 2 * d.A i := by
  simp only [joint, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add,
    mul_left_comm h (t * L), q.Ksum i, q.Hsum i]
  linarith only [q.basic.A_lower i, mul_le_mul_of_nonneg_right
    (q.tiny.trans (pow_le_pow_left₀ q.zpos.le hi 3)) (q.basic.x_nonneg i)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
