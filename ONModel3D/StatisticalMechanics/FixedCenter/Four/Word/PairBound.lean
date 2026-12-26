module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Young

/-! Bounds for a primary word paired with an incident terminal edge and for the shifted words themselves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


variable {t K : ℝ}

theorem terminal_product (ht : Small t) {r a : ℝ} (ha : a ≤ 2 * K * r)
    (x : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    tiltSize t * |x| * (a / 2 * (u + v)) ≤
      tolerance t * (r * x) ^ 2 + price t K * (u ^ 2 + v ^ 2) := by
  have h₁ : a / 2 ≤ K * r := by linarith only [ha]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (add_nonneg hu hv)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg ht.tilt_pos.le (abs_nonneg x))
  have h₄ := weighted_young ht K (r * |x|) u v
  rw [mul_pow r, sq_abs] at h₄
  rw [mul_pow r]
  linarith only [h₃, h₄]

theorem pair_young (ht : Small t) {r q a : ℝ} (hr : floorSize t ≤ r) (hq : floorSize t ≤ q)
    (ha : a ≤ 2 * K * r) (x y : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    tiltSize t * |x| * (a / 2 * (u + v) + tiltSize t * |y|) ≤
      2 * tolerance t * (r * x) ^ 2 +
        (tolerance t * (q * y) ^ 2 + price t K * (u ^ 2 + v ^ 2)) := by
  linarith only [weighted_product ht hr hq x y, terminal_product ht ha x hu hv]

theorem shifted_young (ht : Small t) (hK : 1 ≤ K) (x : ℝ) {u v y : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : y ≤ u + v) :
    tiltSize t * |x| * y ≤
      tolerance t * (1 * x) ^ 2 + price t K * (u ^ 2 + v ^ 2) := by
  have h₁ := hy.trans (le_mul_of_one_le_left (add_nonneg hu hv) hK)
  refine (mul_le_mul_of_nonneg_left h₁ (mul_nonneg ht.tilt_pos.le (abs_nonneg x))).trans ?_
  rw [one_mul, ← sq_abs x]
  exact weighted_young ht K |x| u v

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
