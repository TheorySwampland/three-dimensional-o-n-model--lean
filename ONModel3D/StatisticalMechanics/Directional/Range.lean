module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The density ratio estimate and its pointwise linear majorant
in ising-ii/random.md, lines 93–105. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

theorem range_le_tanh {a b c : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b)
    (hc : 0 ≤ c) (hr : b ≤ a * Real.exp (4*c)) :
    (b-1)*(1-a)/(b-a) ≤ Real.tanh c := by
  rw [Real.tanh_eq]
  rcases (ha1.trans hb1).eq_or_lt with hab | hab
  · rw [hab, sub_self, div_zero]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self hc))) (by positivity)
  have hb : 0 ≤ b := zero_le_one.trans hb1
  have h₁ : Real.sqrt b * Real.exp (-c) ≤ Real.sqrt a * Real.exp c := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt hb, Real.sq_sqrt ha.le]
    refine (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans_eq ?_
    rw [mul_assoc, sq, ← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
    ring_nf
  have h₂ : (b-1)*(1-a) ≤ (Real.sqrt b - Real.sqrt a)^2 := by
    have h := sq_nonneg (Real.sqrt b * Real.sqrt a - 1)
    rw [sub_sq, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt ha.le] at h
    rw [sub_sq, Real.sq_sqrt hb, Real.sq_sqrt ha.le]
    linarith only [h]
  rw [div_le_div_iff₀ (sub_pos.mpr hab) (by positivity)]
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans ?_
  have h := mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hab.le)) (sub_nonneg.mpr h₁)
  rw [show b-a = (Real.sqrt b)^2 - (Real.sqrt a)^2 by rw [Real.sq_sqrt hb, Real.sq_sqrt ha.le]]
  linarith only [h]

theorem positive_part_le {a b r : ℝ} (ha1 : a ≤ 1) (hb1 : 1 ≤ b) (hab : a < b)
    (hr : r ∈ Set.Icc a b) : max (r-1) 0 ≤ (b-1)*(r-a)/(b-a) := by
  apply max_le
  · rw [le_div_iff₀ (sub_pos.mpr hab)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hr.2)]
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hr.1))
      (sub_nonneg.mpr hab.le)

end QFTModel.ONModel3D.StatisticalMechanics.Directional
