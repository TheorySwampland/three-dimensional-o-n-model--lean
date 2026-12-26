module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Second

/-! A two-term Young bound for the angular products and the quadratic inflation from the auxiliary field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


variable {t K : ℝ}

def tolerance (t : ℝ) := tiltSize t * multiplier t

theorem Small.tolerance_pos (ht : Small t) : 0 < tolerance t :=
  mul_pos ht.tilt_pos ht.multiplier_pos

theorem weighted_young (ht : Small t) (K z x y : ℝ) :
    tiltSize t * z * (K * (x + y)) ≤
      tolerance t * z ^ 2 + price t K * (x ^ 2 + y ^ 2) := by
  have he := ht.multiplier_pos
  have h₁ := sq_nonneg (multiplier t * z - K * x)
  have h₂ := sq_nonneg (multiplier t * z - K * y)
  have h₃ : multiplier t * (z * (K * (x + y))) ≤
      multiplier t ^ 2 * z ^ 2 + K ^ 2 * (x ^ 2 + y ^ 2) := by
    linarith only [h₁, h₂, sq_nonneg (K * x), sq_nonneg (K * y)]
  unfold tolerance price
  apply le_of_mul_le_mul_left _ he
  rw [mul_add (multiplier t), ← mul_assoc (multiplier t) (_ / multiplier t),
    mul_div_cancel₀ _ he.ne']
  linarith only [mul_le_mul_of_nonneg_left h₃ ht.tilt_pos.le]

theorem weighted_product (ht : Small t) {r q : ℝ} (hr : floorSize t ≤ r)
    (hq : floorSize t ≤ q) (x y : ℝ) :
    tiltSize t * |x| * (tiltSize t * |y|) ≤
      tolerance t * ((r * x) ^ 2 + (q * y) ^ 2) := by
  have hf := ht.floor_pos.le
  have h₁ : floorSize t ^ 2 * (|x| * |y|) ≤ (r * x) ^ 2 + (q * y) ^ 2 := by
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right hr (abs_nonneg x))
      (mul_le_mul_of_nonneg_right hq (abs_nonneg y)) (mul_nonneg hf (abs_nonneg _))
      (mul_nonneg (hf.trans hr) (abs_nonneg _))
    have h₃ := sq_nonneg (r * |x| - q * |y|)
    rw [mul_pow _ x, mul_pow _ y, ← sq_abs x, ← sq_abs y]
    linarith only [h₂, h₃, mul_nonneg (sq_nonneg (floorSize t))
      (mul_nonneg (abs_nonneg x) (abs_nonneg y))]
  calc
    _ = tiltSize t * (tiltSize t * (|x| * |y|)) := by ring
    _ ≤ tiltSize t * (multiplier t * floorSize t ^ 2 * (|x| * |y|)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht.tilt_le (by positivity)) ht.tilt_pos.le
    _ = tolerance t * (floorSize t ^ 2 * (|x| * |y|)) := by unfold tolerance; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ ht.tolerance_pos.le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
