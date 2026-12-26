module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For the homogeneous field in disorder/average.md, the row sum S
has derivative -d/t. Applying the finite differential bound to the
derivative of S^(-11/5) cancels the entire power of S. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mass

open Set

variable {C h t s d : ℝ}

theorem slope_le (ht : 0 < t) (hs : 0 < s)
    (hd : t ^ 2 * d ≤ C * (t * s) ^ (16 / 5 : ℝ)) :
    -d / t * (-(11 / 5) : ℝ) * s ^ (-(11 / 5 : ℝ) - 1) ≤
      11 / 5 * C * t ^ (1 / 5 : ℝ) := by
  have he : t ^ (16 / 5 : ℝ) = t ^ (1 / 5 : ℝ) * t ^ 3 := by
    rw [show (16 / 5 : ℝ) = 1 / 5 + (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_add ht,
      Real.rpow_natCast]
  rw [Real.mul_rpow ht.le hs.le, he] at hd
  rw [show -(11 / 5 : ℝ) - 1 = -(16 / 5 : ℝ) by norm_num, Real.rpow_neg hs.le]
  have hd' : d ≤ C * t ^ (1 / 5 : ℝ) * t * s ^ (16 / 5 : ℝ) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < t ^ 2)
    exact hd.trans_eq (by ring)
  calc
    _ = 11 / 5 * d / (t * s ^ (16 / 5 : ℝ)) := by ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hd' (by norm_num : (0 : ℝ) ≤ 11 / 5)).trans_eq (by ring)

theorem inverse_power_le (hC : 0 < C) (hh : 0 < h) {S D : ℝ → ℝ}
    (hc : ContinuousOn S (Icc 0 h)) (hp : ∀ t ∈ Icc 0 h, 0 < S t)
    (hd : ∀ t ∈ Ioo 0 h, HasDerivAt S (-(D t) / t) t)
    (hb : ∀ t ∈ Ioo 0 h, t ^ 2 * D t ≤ C * (t * S t) ^ (16 / 5 : ℝ)) :
    S h ^ (-(11 / 5 : ℝ)) ≤ S 0 ^ (-(11 / 5 : ℝ)) + 11 / 5 * C * h ^ (6 / 5 : ℝ) := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun u => S u ^ (-(11 / 5 : ℝ)))
    (fun u => -(D u) / u * (-(11 / 5) : ℝ) * S u ^ (-(11 / 5 : ℝ) - 1)) hh
    (hc.rpow_const fun u hu => .inl (hp u hu).ne') fun u hu =>
      (hd u hu).rpow_const (.inl (hp u (Ioo_subset_Icc_self hu)).ne')
  have hs := slope_le ht.1 (hp t (Ioo_subset_Icc_self ht)) (hb t ht)
  rw [he, sub_zero, div_le_iff₀ hh] at hs
  rw [← sub_le_iff_le_add']
  refine hs.trans ?_
  have ht' := Real.rpow_le_rpow ht.1.le ht.2.le (by norm_num : (0 : ℝ) ≤ 1/5)
  rw [show (6 / 5 : ℝ) = 1 / 5 + 1 by norm_num, Real.rpow_add_one hh.ne', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (by positivity)) hh.le

/-- Multiplying before passing to the limit avoids taking a negative
power at the limiting positive-field mass. -/
theorem multiply_power (hs : 0 < s) {B : ℝ} (hb : s ^ (-(11 / 5 : ℝ)) ≤ B) :
    1 ≤ B * s ^ (11 / 5 : ℝ) := by
  rw [Real.rpow_neg hs.le, ← one_div] at hb
  exact (div_le_iff₀ (by positivity)).mp hb

theorem mass_power (hC : 0 < C) (hh : 0 < h) (hs : 0 ≤ s)
    (hb : 1 ≤ C * h ^ (6 / 5 : ℝ) * s ^ (11 / 5 : ℝ)) :
    1 ≤ C ^ (5 / 3 : ℝ) * h ^ 2 * s ^ (11 / 3 : ℝ) := by
  have hpow := Real.rpow_le_rpow zero_le_one hb (by norm_num : (0 : ℝ) ≤ 5 / 3)
  rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hh.le, ← Real.rpow_mul hs,
    show (6 / 5 : ℝ) * (5 / 3) = 2 by norm_num, Real.rpow_two,
    show (11 / 5 : ℝ) * (5 / 3) = 11 / 3 by norm_num] at hpow
  exact hpow

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mass
