module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Row

/-! Two applications of the row estimate give a fourth moment bound.
The first controls each mixed third moment. In the second the leading
normalization cancels against the first moment of the inserted charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor

open Set

variable {x y a b z c d e M U : ℝ}

theorem Row.third (h : Row 1 x a y z c) (hx : |x| = M) (ha : 0 ≤ a)
    (hu : |x*y-z| ≤ U) : |c-a*y| ≤ 4*M*U := by
  have hs : √(x^2-a) ≤ M := (Real.sqrt_le_sqrt (sub_le_self _ ha)).trans_eq
    ((Real.sqrt_sq_eq_abs x).trans hx)
  have hp := (abs_nonneg _).trans_eq hx
  simp only [Row, one_mul, mul_one, hx] at h
  exact h.trans (mul_le_mul (by linarith only [hs] : 2*(M+√(x^2-a)) ≤ 4*M) hu
    (abs_nonneg _) (by positivity))

private theorem middle (h : Row 1 x a y z c) (hx : |x| = M) (hy : |y| = M)
    (ha : a ∈ Icc 0 (M^2)) (hu : |x*y-z| ≤ U) :
    |z| + √(z^2-c*y) ≤ 4*(M^2 + U) := by
  have hp := (abs_nonneg _).trans_eq hx
  have hU := (abs_nonneg _).trans hu
  have hz : |z| ≤ M^2 + U := by
    have hs := abs_sub_abs_le_abs_sub z (x*y)
    rw [abs_mul, hx, hy, ← sq, abs_sub_comm] at hs
    linarith only [hu,hs]
  have hc : |c| ≤ M^2*M + 4*M*U := by
    have hs := abs_sub_abs_le_abs_sub c (a*y)
    rw [abs_mul, abs_of_nonneg ha.1, hy] at hs
    linarith only [h.third hx ha.1 hu, hs, mul_le_mul_of_nonneg_right ha.2 hp]
  have he : √(z^2-c*y) ≤ 3*(M^2 + U) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have ht := neg_le_abs (c*y)
    rw [abs_mul,hy] at ht
    have h₂ := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs] at h₂
    linarith only [h₂, ht, mul_le_mul_of_nonneg_right hc hp, sq_nonneg U, sq_nonneg (M^2),
      mul_nonneg (sq_nonneg M) hU]
  linarith only [hz,he]

private theorem difference (h : Row 1 y b x z d) (hy : |y| = M) (hb : b ∈ Icc 0 (M^2))
    (hu : |x*y-z| ≤ U) : |z*b-y*d| ≤ 5*M^2*U := by
  have hp := (abs_nonneg _).trans_eq hy
  have hd := h.third (U := U) hy hb.1 (by rw [mul_comm y]; exact hu)
  rw [show z*b-y*d = -(b*(x*y-z)) - y*(d-b*x) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul y, abs_of_nonneg hb.1, hy]
  linarith only [mul_le_mul hb.2 hu (abs_nonneg _) (sq_nonneg M),
    mul_le_mul_of_nonneg_left hd hp]

theorem fourth (h₁ : Row 1 x a y z c) (h₂ : Row 1 y b x z d)
    (h₃ : Row y z c b d e) (hm : 0 < M) (hx : |x| = M) (hy : |y| = M)
    (ha : a ∈ Icc 0 (M^2)) (hb : b ∈ Icc 0 (M^2)) (hu : |x*y-z| ≤ U) :
    |e-a*b| ≤ 44*(M^2+U)*U := by
  have hU := (abs_nonneg _).trans hu
  have hv := middle h₁ hx hy ha hu
  have hw := difference h₂ hy hb hu
  have h₄ : |y*(y*e-c*b)| ≤ 2*(4*(M^2+U))*(5*M^2*U) :=
    LE.le.trans h₃ (mul_le_mul (mul_le_mul_of_nonneg_left hv zero_le_two) hw
      (abs_nonneg _) (by positivity))
  have h₅ : |y*(c-a*y)*b| ≤ M*(4*M*U)*M^2 := by
    rw [abs_mul, abs_mul, hy, abs_of_nonneg hb.1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h₁.third hx ha.1 hu) hm.le) hb.2 hb.1 (by positivity)
  have ht := (abs_add_le _ _).trans (add_le_add h₄ h₅)
  rw [show y*(y*e-c*b)+y*(c-a*y)*b = y^2*(e-a*b) by ring, abs_mul, abs_pow, hy] at ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  linarith only [ht, mul_nonneg (sq_nonneg M) (sq_nonneg U)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor
end
