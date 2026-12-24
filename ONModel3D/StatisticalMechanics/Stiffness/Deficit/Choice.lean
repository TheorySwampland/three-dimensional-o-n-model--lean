module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-! The sides of the column and the strength of the field as powers of the angle.
All errors of one step are then bounded by the inverse square of the logarithm
of the angle, uniform-phase-diagram/ordering/deficit.md, section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit


/-- A column of the size of a power of the angle. -/
theorem exists_column {x : ℝ} (hx : 1 ≤ x) : ∃ (L n : ℕ) (V : ℝ), 0 < n ∧
    V = n * (2 * L + 1)^2 ∧
      (2 * (L:ℝ) + 1)^2 / n + Real.exp (-(3000 * x))^(1/125:ℝ) * (1 + V) +
        1 / (2 + Real.log V)^2 + 1 / Real.exp (-x)^2 *
          (1 / n + 1 / (2 * L + 1) + Real.exp (-(3000 * x))) ≤ 3131 / x^2 ∧
      2 + Real.log V ≤ 42 * x ∧ 1 ≤ V := by
  have hx0 : 0 < x := one_pos.trans_le hx
  let y := Real.exp x
  have hy0 : 0 < y := Real.exp_pos x
  have hy1 : 1 ≤ y := Real.one_le_exp hx0.le
  have hxy : x ≤ y := by linarith only [Real.add_one_le_exp x]
  let L := ⌈y^4⌉₊
  let l : ℝ := 2 * L + 1
  have hL1 : y^4 ≤ L := Nat.le_ceil _
  have hL2 : (L:ℝ) < y^4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hy4 : 1 ≤ y^4 := one_le_pow₀ hy1
  have hl1 : y^4 ≤ l := by
    change y^4 ≤ 2 * (L:ℝ) + 1
    linarith only [hL1, hy4]
  have hl2 : l ≤ 5 * y^4 := by
    change 2 * (L:ℝ) + 1 ≤ _
    linarith only [hL2, hy4]
  have hl0 : 0 < l := (pow_pos hy0 4).trans_le hl1
  have hl : 1 ≤ l := hy4.trans hl1
  let V := l^5
  have hn : (((2 * L + 1)^3 : ℕ) : ℝ) = l^3 := by
    push_cast
    rfl
  have hV1 : y^20 ≤ V := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hl1 5)
    ring
  have hV2 : V ≤ 3125 * y^20 := by
    refine (pow_le_pow_left₀ hl0.le hl2 5).trans_eq ?_
    ring
  have hV0 : 0 < V := pow_pos hl0 5
  have hlog (m : ℕ) : Real.log (y^m) = m * x := by rw [Real.log_pow, Real.log_exp]
  have hg1 : 20 * x ≤ Real.log V := by
    have h1 := Real.log_le_log (by positivity) hV1
    rw [hlog] at h1
    exact_mod_cast h1
  have hg2 : Real.log V ≤ 20 + 20 * x := by
    have h1 := Real.log_le_log hV0 hV2
    rw [Real.log_mul (by norm_num) (by positivity), hlog] at h1
    have h2 : Real.log 3125 ≤ 20 := by
      rw [show (3125:ℝ) = 5^5 by norm_num, Real.log_pow]
      have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num)
      push_cast
      linarith only [h3]
    push_cast at h1
    linarith only [h1, h2]
  have hh : Real.exp (-(3000 * x)) = 1 / y^3000 := by
    rw [Real.exp_neg, one_div, ← Real.exp_natCast_mul]
    norm_num
  have hh' : Real.exp (-(3000 * x))^(1/125:ℝ) = 1 / y^24 := by
    have h1 : -(3000 * x) * (1/125) = -((24 : ℕ) * x) := by
      push_cast
      ring
    rw [← Real.exp_mul, h1, Real.exp_neg, Real.exp_natCast_mul, one_div]
  have hr : 1 / Real.exp (-x)^2 = y^2 := by
    rw [Real.exp_neg, inv_pow, one_div, inv_inv]
  refine ⟨L, (2 * L + 1)^3, V, by positivity, ?_, ?_, ?_, one_le_pow₀ hl⟩
  · rw [hn]
    change l^5 = l^3 * l^2
    ring
  · rw [hn, hh', hh, hr]
    change l^2 / l^3 + 1 / y^24 * (1 + V) + 1 / (2 + Real.log V)^2 +
      y^2 * (1 / l^3 + 1 / l + 1 / y^3000) ≤ _
    have hz : 1 / y^2 ≤ 1 / x^2 :=
      one_div_le_one_div_of_le (pow_pos hx0 2) (pow_le_pow_left₀ hx0.le hxy 2)
    have hd (a b : ℕ) (hab : a ≤ b) : 1 / y^b ≤ 1 / y^a :=
      one_div_le_one_div_of_le (pow_pos hy0 a) (pow_le_pow_right₀ hy1 hab)
    have hl' : 1 / l ≤ 1 / y^4 := one_div_le_one_div_of_le (pow_pos hy0 4) hl1
    have e1 : l^2 / l^3 ≤ 1 / y^2 := by
      refine le_trans (le_of_eq ?_) (hl'.trans (hd 2 4 (by norm_num)))
      field_simp
    have e2 : 1 / y^24 * (1 + V) ≤ 3126 * (1 / y^2) := by
      have h1 : 1 / y^24 * (3125 * y^20) = 3125 * (1 / y^4) := by
        field_simp
      have h2 := mul_le_mul_of_nonneg_left hV2 (by positivity : 0 ≤ 1 / y^24)
      rw [h1] at h2
      rw [mul_add, mul_one]
      linarith only [h2, hd 2 24 (by norm_num), hd 2 4 (by norm_num)]
    have e3 : 1 / (2 + Real.log V)^2 ≤ 1 / x^2 :=
      one_div_le_one_div_of_le (pow_pos hx0 2) (pow_le_pow_left₀ hx0.le
        (by linarith only [hg1, hx0]) 2)
    have e4 : y^2 * (1 / l^3 + 1 / l + 1 / y^3000) ≤ 3 * (1 / y^2) := by
      have h1 : 1 / l^3 ≤ 1 / y^4 := by
        refine (one_div_le_one_div_of_le hl0 ?_).trans hl'
        exact le_self_pow₀ hl (by norm_num)
      have h2 : 1 / l^3 + 1 / l + 1 / y^3000 ≤ 3 * (1 / y^4) := by
        linarith only [h1, hl', hd 4 3000 (by norm_num)]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      field_simp
    have e5 : 3131 / x^2 = 3130 * (1 / x^2) + 1 / x^2 := by ring
    linarith only [e1, e2, e3, e4, e5, hz]
  · linarith only [hg2, hx]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
