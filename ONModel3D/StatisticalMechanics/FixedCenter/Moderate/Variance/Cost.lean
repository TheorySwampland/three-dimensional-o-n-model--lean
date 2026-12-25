module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Definition

/-! The cost of one visit at a typical prediction, a small prediction and a large
prediction, research/critical-state/work/moderate.md, section 五. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance

variable {t p h l M L x d z : ℝ}

/-- The cost in units of the inverse field. -/
theorem cost_le (ht : 0 < t) (hp : 0 < p) (hh : h = t * p) (hl : l = t ^ (1/3 : ℝ))
    (hM : 0 < M) (hlM : l ≤ M / 2) (hL : 0 ≤ L) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hz : 0 ≤ z)
    (hz3 : z ≤ 3) (hd : d ^ 2 ≤ 2 * x ^ 2 * z) :
    h * cost h p l x d ≤ 4 * t / M ^ 2 + t + t ^ (1/3 : ℝ) * (if x < M / 2 then 1 else 0) +
      2 * L * z + 6 * (if L < x then 1 else 0) := by
  have hl0 : 0 < l := hl ▸ Real.rpow_pos_of_pos ht _
  have hl3 : l ^ 3 = t := by
    rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have h1 : 0 ≤ 4 * t / M ^ 2 := by positivity
  have h2 : 0 ≤ 2 * L * z := by positivity
  have h3 : 0 ≤ 6 * (if L < x then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have h4 : 0 < h := hh ▸ mul_pos ht hp
  rw [← hl]
  by_cases hc : l ≤ x
  · have hx0 : 0 < x := hl0.trans_le hc
    have e : h * cost h p l x d = t / x ^ 2 + d ^ 2 / x + t := by
      rw [cost, ite_eq_left hc]
      subst hh
      field_simp
    have h5 : d ^ 2 / x ≤ 2 * (x * z) := by
      rw [div_le_iff₀ hx0]
      linarith
    have h6 : x * z ≤ L * z + 3 * (if L < x then 1 else 0) := by
      split_ifs with h
      · nlinarith [mul_nonneg hL hz]
      · nlinarith
    have h7 : t / x ^ 2 ≤ 4 * t / M ^ 2 + l * (if x < M / 2 then 1 else 0) := by
      split_ifs with h
      · have : t / x ^ 2 ≤ l := by
          rw [div_le_iff₀ (by positivity), ← hl3, pow_succ']
          gcongr
        linarith
      · have h8 : M ^ 2 ≤ 4 * x ^ 2 := by nlinarith
        have : t / x ^ 2 ≤ 4 * t / M ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    rw [e]
    linarith
  · have e : h * cost h p l x d = x := by
      rw [cost, ite_eq_right hc]
      field_simp
    have hs : x < M / 2 := (not_le.mp hc).trans_le hlM
    rw [e, ite_eq_left hs]
    linarith [not_le.mp hc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance
end
