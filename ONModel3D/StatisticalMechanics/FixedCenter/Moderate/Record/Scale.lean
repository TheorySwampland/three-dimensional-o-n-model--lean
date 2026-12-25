module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The choice of the block scale in the tail estimate, and the elementary inequalities for it.
See research/critical-state/work/moderate.md, section 三, item 6. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record


variable {p r e y P B C D K L l δ q : ℝ}

theorem one_le_log (hp : 0 < p) (hp2 : p ≤ 1 / 2) : 1 ≤ Real.log (2 / p) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 : (4 : ℝ) ≤ 2 / p := by
    rw [le_div_iff₀ hp]
    linarith
  exact Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 4).trans h1)

/-- A dyadic scale between `B y / r²` and twice this number. -/
theorem exists_dyadic (hB : 1 ≤ B) (hy : 1 ≤ y) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ i : ℕ, B * y / r ^ 2 ≤ (2:ℝ) ^ i ∧ (2:ℝ) ^ i ≤ 2 * (B * y / r ^ 2) := by
  have h1 : 1 ≤ B * y / r ^ 2 := by
    rw [one_le_div (by positivity)]
    nlinarith [one_le_mul_of_one_le_of_one_le hB hy]
  obtain ⟨n, h2, h3⟩ := exists_nat_pow_near h1 (one_lt_two (α := ℝ))
  refine ⟨n + 1, h3.le, ?_⟩
  rw [pow_succ]
  linarith

theorem scale_sq_mul_le (hp : 0 < p) (hr : 0 < r) (hpr : p * y ^ 2 ≤ r ^ 4) (hP : 0 ≤ P)
    (hP2 : P ≤ 2 * (B * y / r ^ 2)) : P ^ 2 * p ≤ 4 * B ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP hP2 2) hp.le
  refine h1.trans ?_
  have h2 : (2 * (B * y / r ^ 2)) ^ 2 * p = 4 * B ^ 2 * (p * y ^ 2 / r ^ 4) := by
    field_simp
    ring
  rw [h2]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hpr)

/-- The main term at the chosen scale. -/
theorem scale_power_le (he0 : 0 ≤ e) (he : e < 1 / 2) (hp : 0 < p) (hr : 0 < r)
    (hB : 1 ≤ B) (hy : 1 ≤ y) (hpr : p * y ^ 2 ≤ r ^ 4) (hP1 : 1 ≤ P)
    (hP2 : P ≤ 2 * (B * y / r ^ 2)) (hl : l = (8 * P)⁻¹) :
    P ^ 2 * (p + l ^ 2) ^ e ≤ (4 * B ^ 2 + 1) * (4 * B ^ 2) * (r ^ (-(4 - 4 * e)) * y ^ 2) := by
  have hP0 : 0 < P := one_pos.trans_le hP1
  have h1 := scale_sq_mul_le hp hr hpr hP0.le hP2
  have hA : 1 ≤ 4 * B ^ 2 + 1 := by nlinarith [sq_nonneg B]
  have h2 : p + l ^ 2 ≤ (4 * B ^ 2 + 1) * (P ^ 2)⁻¹ := by
    have h3 : p ≤ 4 * B ^ 2 * (P ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact h1
    have h4 : l ^ 2 ≤ (P ^ 2)⁻¹ := by
      rw [hl, inv_pow]
      exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg P])
    linarith
  have h5 : (p + l ^ 2) ^ e ≤ (4 * B ^ 2 + 1) * P ^ (-(2 * e)) := by
    refine (Real.rpow_le_rpow (by positivity) h2 he0).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have h6 : ((P ^ 2)⁻¹) ^ e = P ^ (-(2 * e)) := by
      rw [← Real.rpow_two, ← Real.rpow_neg hP0.le, ← Real.rpow_mul hP0.le]
      ring_nf
    rw [h6]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hP0.le _)
    have h7 := Real.rpow_le_rpow_of_exponent_le hA (by linarith : e ≤ 1)
    rwa [Real.rpow_one] at h7
  have h8 : P ^ 2 * P ^ (-(2 * e)) = P ^ (2 - 2 * e) := by
    rw [sub_eq_add_neg, Real.rpow_add hP0, Real.rpow_two]
  have hBy : 1 ≤ 2 * (B * y) := by nlinarith [one_le_mul_of_one_le_of_one_le hB hy]
  have h9 : P ^ (2 - 2 * e) ≤ (2 * (B * y)) ^ 2 * r ^ (-(4 - 4 * e)) := by
    refine (Real.rpow_le_rpow hP0.le hP2 (by linarith)).trans ?_
    have h10 : 2 * (B * y / r ^ 2) = 2 * (B * y) * r ^ (-(2:ℝ)) := by
      rw [Real.rpow_neg hr.le, Real.rpow_two]
      ring
    rw [h10, Real.mul_rpow (by linarith) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    have h11 := Real.rpow_le_rpow_of_exponent_le hBy (by linarith : 2 - 2 * e ≤ 2)
    rw [Real.rpow_two] at h11
    have h12 : -(2:ℝ) * (2 - 2 * e) = -(4 - 4 * e) := by ring
    rw [h12]
    exact mul_le_mul_of_nonneg_right h11 (Real.rpow_nonneg hr.le _)
  have h13 := mul_le_mul_of_nonneg_left h5 (sq_nonneg P)
  have h14 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 4 * B ^ 2 + 1)
  rw [← h8] at h14
  refine h13.trans (le_trans (le_of_eq ?_) (h14.trans (le_of_eq ?_))) <;> ring

/-- The Gaussian term at the chosen scale is at most the probability. -/
theorem scale_exp_le (hC : 0 < C) (hp : 0 < p) (hr : 0 < r) (hP : 0 < P)
    (hB : 7744 * C ≤ B) (hy0 : 0 ≤ Real.log (2 / p))
    (hP1 : B * Real.log (2 / p) / r ^ 2 ≤ P) :
    Real.exp (-(r * P / (968 * C) * (r / 4))) *
      Real.exp (C * (121 / P) * (r * P / (968 * C)) ^ 2) ≤ p / 2 := by
  have h1 : -(r * P / (968 * C) * (r / 4)) + C * (121 / P) * (r * P / (968 * C)) ^ 2 =
      -(r ^ 2 * P / (7744 * C)) := by
    field_simp
    ring
  rw [← Real.exp_add, h1]
  have h2 : Real.log (2 / p) ≤ r ^ 2 * P / (7744 * C) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hP1
    have h3 := mul_le_mul_of_nonneg_right hB hy0
    linarith
  refine (Real.exp_le_exp.mpr (neg_le_neg h2)).trans_eq ?_
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- The sum of all terms at the chosen scale. -/
theorem scale_total_le (he0 : 0 ≤ e) (he : e < 1 / 2) (hp : 0 < p) (hr : 0 < r)
    (hr1 : r ≤ 1) (hB : 1 ≤ B) (hy : 1 ≤ y) (hpr : p * y ^ 2 ≤ r ^ 4) (hP1 : 1 ≤ P)
    (hP2 : P ≤ 2 * (B * y / r ^ 2)) (hl : l = (8 * P)⁻¹) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hq : 0 ≤ q) (hδ : δ ≤ 2 * p) :
    4 / r ^ 2 * (L * (P ^ 2 * (p * (D * ((p + l ^ 2) ^ e + q) + δ)))) + p + 16 / r ^ 2 * q ≤
      (4 * L * D * ((4 * B ^ 2 + 1) * (4 * B ^ 2)) + 32 * L * B ^ 2 + 1) * p *
        r ^ (-(6 - 4 * e)) * y ^ 2 + (16 * L * D * B ^ 2 + 16) / r ^ 2 * q := by
  have hP0 : 0 < P := one_pos.trans_le hP1
  have h1 := scale_sq_mul_le hp hr hpr hP0.le hP2
  have h2 := scale_power_le he0 he hp hr hB hy hpr hP1 hP2 hl
  set W := r ^ (-(6 - 4 * e)) with hW
  have hr2 : (1 : ℝ) / r ^ 2 = r ^ (-(2:ℝ)) := by
    rw [Real.rpow_neg hr.le, Real.rpow_two, one_div]
  have h3 : 1 / r ^ 2 * r ^ (-(4 - 4 * e)) = W := by
    rw [hr2, ← Real.rpow_add hr, hW]
    ring_nf
  have h4 : 1 / r ^ 2 ≤ W := by
    rw [hr2]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have h5 : 1 ≤ W := by
    refine le_trans ?_ h4
    rw [one_le_div (by positivity)]
    exact pow_le_one₀ hr.le hr1
  have hW0 : 0 ≤ W := zero_le_one.trans h5
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy
  have hWy : W ≤ W * y ^ 2 := le_mul_of_one_le_right hW0 hy2
  have hr0 : 0 ≤ 1 / r ^ 2 := by positivity
  have t1 : 1 / r ^ 2 * (P ^ 2 * (p + l ^ 2) ^ e) ≤
      (4 * B ^ 2 + 1) * (4 * B ^ 2) * (W * y ^ 2) := by
    refine (mul_le_mul_of_nonneg_left h2 hr0).trans_eq ?_
    rw [← h3]
    ring
  have t2 : 1 / r ^ 2 * (P ^ 2 * p) ≤ 4 * B ^ 2 * (1 / r ^ 2) := by
    refine (mul_le_mul_of_nonneg_left h1 hr0).trans_eq ?_
    ring
  have t3 : 1 / r ^ 2 * (P ^ 2 * p * δ) ≤ 8 * B ^ 2 * p * (W * y ^ 2) := by
    have e1 := mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ P ^ 2 * p)
    have e2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * p)
    have e3 := mul_le_mul_of_nonneg_left (e1.trans e2) hr0
    have e4 := mul_le_mul_of_nonneg_right (h4.trans hWy) (by positivity : 0 ≤ 8 * B ^ 2 * p)
    linarith
  have t4 : p ≤ p * (W * y ^ 2) := le_mul_of_one_le_right hp.le (h5.trans hWy)
  have u1 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ 4 * L * D * p)
  have u2 := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ 4 * L * D * q)
  have u3 := mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ 4 * L)
  have e5 : 4 / r ^ 2 = 4 * (1 / r ^ 2) := by ring
  have e6 : 16 / r ^ 2 = 16 * (1 / r ^ 2) := by ring
  have e7 : (16 * L * D * B ^ 2 + 16) / r ^ 2 = (16 * L * D * B ^ 2 + 16) * (1 / r ^ 2) := by ring
  rw [e5, e6, e7]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
