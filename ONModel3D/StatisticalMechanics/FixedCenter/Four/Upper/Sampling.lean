module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Control

/-! Separation of the sampling error using the two bounds on the perturbed quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


theorem linear_or_square {B R t L r s z : ℝ}
    (hB : 0 < B) (ht : 0 < t) (hL : 1 ≤ L) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (hu : z ≤ L * (r + t * s)) (ha : R * B ≤ z ^ 2) (hb : t * R ≤ z) :
    R ≤ 4 * L ^ 2 * (r ^ 2 / B + s) := by
  by_cases hk : z ≤ 2 * L * (t * s)
  · have h₁ : R ≤ 2 * L * s := by
      apply le_of_mul_le_mul_left _ ht
      exact hb.trans (hk.trans_eq (by ring))
    exact h₁.trans (mul_le_mul (by nlinarith only [hL]) (le_add_of_nonneg_left
      (div_nonneg (sq_nonneg r) hB.le)) hs (by positivity))
  · have h₁ : z ≤ 2 * L * r := by linarith only [hu, hk]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs)
      (by positivity : 0 ≤ 4 * L ^ 2))
    rw [← mul_div_assoc, le_div_iff₀ hB]
    exact ha.trans ((pow_le_pow_left₀ hz h₁ 2).trans_eq (by ring))

variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (q : Control d u h M z t L)
include q

theorem Control.pair_zero (i j : I) (hk : d.K i j = 0) : d.R i j ≤ 0 := by
  obtain ⟨r, _, hr, _, ht | hb⟩ := q.sample.pair i j
  · apply le_of_mul_le_mul_left _ q.tpos
    have he := q.basic.H_upper i j
    rw [hk, mul_zero] at he
    rw [hk, mul_zero, zero_mul, add_zero] at hr
    rw [mul_zero]
    exact ht.trans (hr.trans (mul_nonpos_of_nonneg_of_nonpos q.Lpos.le he))
  · have e : d.H i j = 0 := le_antisymm
      ((q.basic.H_upper i j).trans_eq (by rw [hk, mul_zero])) (q.basic.H_nonneg i j)
    simpa [e] using hb

theorem Control.pair_le (i j : I) :
    d.R i j ≤ 4 * L ^ 2 * (charge d t L i j + d.K i j * d.δ i j) := by
  have hL := q.one
  have hk := q.basic.K_nonneg i j
  have hd := q.sample.delta_nonneg i j
  have hc := q.charge_nonneg i j
  by_cases he : d.K i j = 0
  · exact (q.pair_zero i j he).trans (by positivity)
  have hB := q.Bpos i j
    (lt_of_le_of_ne (q.basic.x_nonneg i) (fun e => he (q.Kleft i j e.symm)))
    (lt_of_le_of_ne (q.basic.x_nonneg j)
      (fun e => he ((q.basic.K_symm i j).trans (q.Kleft j i e.symm))))
  obtain ⟨r, hr, hu, ha, hb | hb⟩ := q.sample.pair i j
  · unfold charge
    rw [← min_add_add_right, mul_min_of_nonneg _ _ (by positivity : 0 ≤ 4 * L ^ 2)]
    apply le_min
    · exact linear_or_square hB q.tpos hL (mul_nonneg hk hd) hr
        (hu.trans_eq (by unfold joint; ring)) ha hb
    · rw [add_assoc]
      exact linear_or_square hB q.tpos hL
        (add_nonneg (mul_nonneg q.Lpos.le hk) (mul_nonneg hk hd)) hr
        (hu.trans_eq (by ring)) ha hb
  · exact hb.trans (mul_le_mul (by nlinarith only [hL])
      ((q.base_le i j).trans (le_add_of_nonneg_right (mul_nonneg hk hd)))
      (q.base_nonneg i j) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
