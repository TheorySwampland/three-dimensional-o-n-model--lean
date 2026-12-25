module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The exponents of the recursion. The second rotation is a dyadic multiple of
the first between `t^b` and `2 t^b` with `b = 17/100`, and the error of the
exchange is a positive power of the rotation, moderate.md, section 8, item 3. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure

open Filter
open scoped Topology

theorem exists_scale {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ∃ j : ℕ, y ≤ 2^j * x ∧ 2^j * x ≤ 2 * y := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near ((one_le_div hx).mpr hxy) one_lt_two
  refine ⟨n + 1, (div_le_iff₀ hx).mp h2.le, ?_⟩
  have h3 := (le_div_iff₀ hx).mp h1
  rw [pow_succ]
  linarith only [h3]

/-- Positive powers are small near the origin. -/
theorem eventually_small {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ → t^a ≤ c := by
  refine ⟨c^a⁻¹, Real.rpow_pos_of_pos hc _, fun t ht h => ?_⟩
  refine (Real.rpow_le_rpow ht.le h.le ha.le).trans_eq ?_
  rw [← Real.rpow_mul hc.le, inv_mul_cancel₀ ha.ne', Real.rpow_one]

theorem mul_log_le {η : ℝ} (hη : 0 < η) :
    η * Real.log (2 / η) ≤ 1000 * η^(499/500 : ℝ) := by
  have h1 := Real.log_le_rpow_div (div_pos two_pos hη).le (show (0:ℝ) < 1/500 by norm_num)
  have h2 : (2:ℝ)^(1/500 : ℝ) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (show (1/500 : ℝ) ≤ 1 by norm_num)).trans_eq ?_
    rw [Real.rpow_one]
  have h3 : η = η^(499/500 : ℝ) * η^(1/500 : ℝ) := by
    rw [← Real.rpow_add hη]
    norm_num
  have h4 : 0 < η^(1/500 : ℝ) := Real.rpow_pos_of_pos hη _
  have h5 : 0 < η^(499/500 : ℝ) := Real.rpow_pos_of_pos hη _
  rw [Real.div_rpow two_pos.le hη.le] at h1
  calc
    η * Real.log (2 / η) ≤ η * ((2:ℝ)^(1/500 : ℝ) / η^(1/500 : ℝ) / (1/500)) :=
      mul_le_mul_of_nonneg_left h1 hη.le
    _ = 500 * (2:ℝ)^(1/500 : ℝ) * η^(499/500 : ℝ) := by
      nth_rewrite 1 [h3]
      field_simp
    _ ≤ _ := by
      have h6 := mul_le_mul_of_nonneg_right h2 h5.le
      linarith only [h6]

/-- The error of the exchange after division by the square of the second rotation. -/
theorem error_le {A C p t w : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (hp : 0 ≤ p) (ht : 0 < t) (ht1 : t ≤ 1)
    (hw : t^(17/100 : ℝ) ≤ w) :
    p * (C * (A * t^(8/23 : ℝ)) * Real.log (2 / (A * t^(8/23 : ℝ)))) / (3 * w^2) ≤
      1000 * p * C * A^(499/500 : ℝ) * t^(7/1000 : ℝ) := by
  let η := A * t^(8/23 : ℝ)
  have hη : 0 < η := mul_pos hA (Real.rpow_pos_of_pos ht _)
  have hb : 0 < t^(17/100 : ℝ) := Real.rpow_pos_of_pos ht _
  have hA' : 0 < A^(499/500 : ℝ) := Real.rpow_pos_of_pos hA _
  have h1 := mul_log_le hη
  have h2 : η^(499/500 : ℝ) = A^(499/500 : ℝ) * t^(998/2875 : ℝ) := by
    rw [Real.mul_rpow hA.le (Real.rpow_pos_of_pos ht _).le, ← Real.rpow_mul ht.le]
    norm_num
  have h3 : t^(34/100 : ℝ) ≤ w^2 := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ hb.le hw 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have h4 : t^(998/2875 : ℝ) ≤ t^(7/1000 : ℝ) * t^(34/100 : ℝ) := by
    rw [← Real.rpow_add ht]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have h5 : 0 < t^(7/1000 : ℝ) := Real.rpow_pos_of_pos ht _
  have hw0 : 0 < w^2 := pow_pos (hb.trans_le hw) 2
  rw [div_le_iff₀ (by positivity)]
  have hpC := mul_nonneg hp hC
  calc
    p * (C * η * Real.log (2 / η)) = p * C * (η * Real.log (2 / η)) := by ring
    _ ≤ p * C * (1000 * (A^(499/500 : ℝ) * (t^(7/1000 : ℝ) * w^2))) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hpC
      rw [h2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h4.trans (mul_le_mul_of_nonneg_left h3 h5.le)) hA'.le) (by norm_num)
    _ ≤ _ := by
      have h6 : 0 ≤ p * C * (A^(499/500 : ℝ) * (t^(7/1000 : ℝ) * w^2)) := by positivity
      linarith only [h6]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure
