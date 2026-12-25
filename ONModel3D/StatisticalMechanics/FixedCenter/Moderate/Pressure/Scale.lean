module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The algebra of the variance estimate at the scale of the level, moderate.md, section 6,
item 3. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

/-- The variance estimate as a bound for the slope of the excess. -/
theorem spread_le {K S h m v u D ε : ℝ} (hK : 0 ≤ K) (hu : 0 < u) (hv : 0 < v)
    (hD : m ^ 4 ≤ D) (huv : u ≤ 2 * v) (hvm : v ^ 23 = h * m) (hε : ε ≤ u ^ 8)
    (h : h * m * S ≤ K * (v ^ 8 * (1 + (m / v) ^ 2)) + ε) :
    u ^ 19 * S ≤ (2 ^ 20 * K + 2 ^ 23) * (u ^ 4 + D) := by
  have hD0 : 0 ≤ D := (by positivity : 0 ≤ m ^ 4).trans hD
  have h1 : v ^ 8 * (1 + (m / v) ^ 2) = v ^ 8 + v ^ 6 * m ^ 2 := by field_simp
  have h2 : v ^ 6 * m ^ 2 ≤ v ^ 8 + v ^ 4 * D := by
    have h3 : v ^ 4 * m ^ 4 ≤ v ^ 4 * D := by gcongr
    have h4 : 0 ≤ v ^ 4 * (v ^ 2 - m ^ 2) ^ 2 := by positivity
    have h5 : 0 ≤ v ^ 8 := by positivity
    have h6 : 0 ≤ v ^ 4 * m ^ 4 := by positivity
    linarith
  rw [h1, ← hvm] at h
  have h3 : v ^ 23 * S ≤ K * (2 * v ^ 8 + v ^ 4 * D) + u ^ 8 := by
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hK) hε)
    linarith
  have p (j : ℕ) : u ^ j ≤ 2 ^ j * v ^ j := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hu.le huv j
  have h4 : u ^ 19 * v ^ 8 ≤ 2 ^ 15 * (u ^ 4 * v ^ 23) := by
    calc
      _ = u ^ 4 * v ^ 8 * u ^ 15 := by ring
      _ ≤ u ^ 4 * v ^ 8 * (2 ^ 15 * v ^ 15) := by gcongr; exact p 15
      _ = _ := by ring
  have h5 : u ^ 19 * v ^ 4 ≤ 2 ^ 19 * v ^ 23 := by
    calc
      _ ≤ 2 ^ 19 * v ^ 19 * v ^ 4 := by gcongr; exact p 19
      _ = _ := by ring
  have h6 : u ^ 19 * u ^ 8 ≤ 2 ^ 23 * (u ^ 4 * v ^ 23) := by
    calc
      _ = u ^ 4 * u ^ 23 := by ring
      _ ≤ u ^ 4 * (2 ^ 23 * v ^ 23) := by gcongr; exact p 23
      _ = _ := by ring
  refine le_of_mul_le_mul_right ?_ (pow_pos hv 23)
  calc
    u ^ 19 * S * v ^ 23 = u ^ 19 * (v ^ 23 * S) := by ring
    _ ≤ u ^ 19 * (K * (2 * v ^ 8 + v ^ 4 * D) + u ^ 8) := by gcongr
    _ = K * (2 * (u ^ 19 * v ^ 8) + D * (u ^ 19 * v ^ 4)) + u ^ 19 * u ^ 8 := by ring
    _ ≤ K * (2 * (2 ^ 15 * (u ^ 4 * v ^ 23)) + D * (2 ^ 19 * v ^ 23)) +
        2 ^ 23 * (u ^ 4 * v ^ 23) := by gcongr
    _ = (2 ^ 16 * K * u ^ 4 + 2 ^ 19 * K * D + 2 ^ 23 * u ^ 4) * v ^ 23 := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ K * u ^ 4 := by positivity
      have : 0 ≤ K * D := by positivity
      nlinarith

/-- The admissible range for the scale in the variance estimate. -/
theorem scale_range {h m u v u₀ : ℝ} (hu : 0 < u) (hu₀ : u ≤ u₀ ^ 2) (hu₁ : u₀ ≤ 1) (h0 : 0 < u₀)
    (hv : 0 < v) (hh : 0 ≤ h) (hhu : h ≤ u ^ 21) (hm : m ≤ 1) (hvm : v ^ 23 = h * m)
    (h1 : u ^ 2 ≤ 2 * m) (h2 : u ^ 23 ≤ 2 * (h * m)) :
    v ≤ u₀ ∧ u ≤ 2 * v ∧ v ^ 2 ≤ 4 * m := by
  have hm0 : 0 < m := by nlinarith [pow_pos hu 2]
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_pow_le_pow_left₀ (n := 23) (by norm_num) h0.le ?_
    calc
      v ^ 23 ≤ h * 1 := hvm.trans_le (by gcongr)
      _ ≤ (u₀ ^ 2) ^ 21 := by rw [mul_one]; exact hhu.trans (pow_le_pow_left₀ hu.le hu₀ 21)
      _ = u₀ ^ 42 := by ring
      _ ≤ u₀ ^ 23 := pow_le_pow_of_le_one h0.le hu₁ (by norm_num)
  · refine le_of_pow_le_pow_left₀ (n := 23) (by norm_num) (by positivity) ?_
    rw [mul_pow, hvm]
    have : 0 ≤ h * m := by positivity
    linarith
  · refine le_of_pow_le_pow_left₀ (n := 23) (by norm_num) (by positivity) ?_
    calc
      (v ^ 2) ^ 23 = (h * m) ^ 2 := by rw [← hvm]; ring
      _ ≤ (u ^ 21 * m) ^ 2 := by gcongr
      _ = (u ^ 2) ^ 21 * m ^ 2 := by ring
      _ ≤ (2 * m) ^ 21 * m ^ 2 := by gcongr
      _ = 2 ^ 21 * m ^ 23 := by ring
      _ ≤ 4 ^ 23 * m ^ 23 := by gcongr; norm_num
      _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end
