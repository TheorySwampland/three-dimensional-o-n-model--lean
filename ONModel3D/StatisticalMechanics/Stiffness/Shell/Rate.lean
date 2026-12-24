module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The powers of the two scales in the energy of a shell. The radius l is at most
the power 31/10 of the scale R of the source, continuity/scalar-variance/shell.md
section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open scoped ENNReal

variable {R l : ℕ}

/-- The bound for the energy on a shell. -/
def goal (R l : ℕ) : ℝ≥0∞ := ENNReal.ofReal (R * ((R:ℝ) / l) ^ (1/100 : ℝ))

/-- The density of the mean square. -/
def dense (R l : ℕ) : ℝ≥0∞ := ((R:ℝ≥0∞) / l) ^ (103/100 : ℝ)

/-- The density of the replacement. -/
def sparse (R l : ℕ) : ℝ≥0∞ := ((R:ℝ≥0∞) / (l:ℝ≥0∞) ^ 3) ^ (63/100 : ℝ)

theorem dense_eq (hl : 1 ≤ l) : dense R l = ENNReal.ofReal (((R:ℝ) / l) ^ (103/100 : ℝ)) := by
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_div_of_pos hl0,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, dense]

theorem sparse_eq (hl : 1 ≤ l) :
    sparse R l = ENNReal.ofReal (((R:ℝ) / (l:ℝ) ^ 3) ^ (63/100 : ℝ)) := by
  have hl0 : (0:ℝ) < (l:ℝ) ^ 3 := pow_pos (by exact_mod_cast hl) 3
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_div_of_pos hl0,
    ENNReal.ofReal_pow (Nat.cast_nonneg l), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, sparse]

theorem cast_eq (n : ℕ) : (n:ℝ≥0∞) = ENNReal.ofReal n := (ENNReal.ofReal_natCast n).symm

theorem inv_eq (hl : 1 ≤ l) : (l:ℝ≥0∞)⁻¹ = ENNReal.ofReal (l:ℝ)⁻¹ := by
  rw [cast_eq, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hl)]

section Order

variable (hR : 1 ≤ R) (hl : R ≤ l)
include hR hl

theorem ratio_mem : 0 < (R:ℝ) / l ∧ (R:ℝ) / l ≤ 1 := by
  have h1 : (0:ℝ) < R := by exact_mod_cast hR
  have h2 : (0:ℝ) < l := by exact_mod_cast hR.trans hl
  exact ⟨div_pos h1 h2, (div_le_one h2).mpr (by exact_mod_cast hl)⟩

theorem sparse_le_dense : sparse R l ≤ dense R l := by
  rw [sparse_eq (hR.trans hl), dense_eq (hR.trans hl)]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨h1, h2⟩ := ratio_mem hR hl
  have hl0 : (0:ℝ) < l := by exact_mod_cast hR.trans hl
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  calc ((R:ℝ) / (l:ℝ) ^ 3) ^ (63/100 : ℝ) ≤ (((R:ℝ) / l) ^ 3) ^ (63/100 : ℝ) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        rw [div_pow]
        exact div_le_div_of_nonneg_right (le_self_pow₀ hR1 (by norm_num)) (by positivity)
    _ = ((R:ℝ) / l) ^ (189/100 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]
        norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h1 h2 (by norm_num)

/-- The energy with the weight one over the radius. -/
theorem rate_energy : (l:ℝ≥0∞)⁻¹ * R ≤ goal R l := by
  rw [inv_eq (hR.trans hl), cast_eq R, ← ENNReal.ofReal_mul (by positivity), goal, mul_comm]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg R))
  obtain ⟨h1, h2⟩ := ratio_mem hR hl
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  calc (l:ℝ)⁻¹ ≤ (R:ℝ) / l := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right hR1 (Nat.cast_nonneg l)
    _ = ((R:ℝ) / l) ^ (1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h1 h2 (by norm_num)

/-- The mean square with the weight of the second differences. -/
theorem rate_square : (l:ℝ≥0∞)⁻¹ ^ 2 * ((l:ℝ≥0∞) ^ 3 * dense R l) ≤ goal R l := by
  obtain ⟨h1, h2⟩ := ratio_mem hR hl
  have hl0 : (0:ℝ) < l := by exact_mod_cast hR.trans hl
  rw [inv_eq (hR.trans hl), dense_eq (hR.trans hl), cast_eq l, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), goal]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ((R:ℝ) / l) ^ (103/100 : ℝ) = (R:ℝ) / l * ((R:ℝ) / l) ^ (3/100 : ℝ) := by
    nth_rw 2 [← Real.rpow_one ((R:ℝ) / l)]
    rw [← Real.rpow_add h1]
    norm_num
  rw [e]
  calc _ = (R:ℝ) * ((R:ℝ) / l) ^ (3/100 : ℝ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h1 h2 (by norm_num))
        (Nat.cast_nonneg R)

/-- The product of the energy and the mean square with the weight of the first
differences. -/
theorem rate_product : (l:ℝ≥0∞)⁻¹ * ((R:ℝ≥0∞) ^ (1/2 : ℝ) *
    ((l:ℝ≥0∞) ^ 3 * dense R l) ^ (1/2 : ℝ)) ≤ goal R l := by
  obtain ⟨h1, h2⟩ := ratio_mem hR hl
  have hl0 : (0:ℝ) < l := by exact_mod_cast hR.trans hl
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), inv_eq (hR.trans hl), dense_eq (hR.trans hl),
    cast_eq l, cast_eq R, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), goal]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (R:ℝ) * ((l:ℝ) ^ 3 * ((R:ℝ) / l) ^ (103/100 : ℝ)) =
      (l * (R * ((R:ℝ) / l) ^ (3/200 : ℝ))) ^ (2:ℝ) := by
    have e1 : ((R:ℝ) / l) ^ (103/100 : ℝ) = (R:ℝ) / l * (((R:ℝ) / l) ^ (3/200 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (((R:ℝ) / l) ^ (3/200 : ℝ)), ← Real.rpow_mul h1.le]
      nth_rw 2 [← Real.rpow_one ((R:ℝ) / l)]
      rw [← Real.rpow_add h1]
      norm_num
    rw [e1, Real.rpow_two]
    field_simp
  rw [e, ← Real.rpow_mul (by positivity)]
  norm_num only [Real.rpow_one]
  rw [inv_mul_cancel_left₀ hl0.ne']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h1 h2 (by norm_num))
    (Nat.cast_nonneg R)

/-- The replacement with the weight of the first differences. This is the only
place where the radius must not be too large. -/
theorem rate_replace (h : (l:ℝ) ≤ 2 * (R:ℝ) ^ (31/10 : ℝ)) :
    (l:ℝ≥0∞)⁻¹ * ((l:ℝ≥0∞) ^ 3 * sparse R l) ≤ 2 * goal R l := by
  have hl0 : (0:ℝ) < l := by exact_mod_cast hR.trans hl
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  rw [inv_eq (hR.trans hl), sparse_eq (hR.trans hl), cast_eq l, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), goal,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (l:ℝ) ^ (12/100 : ℝ) ≤ 2 * (R:ℝ) ^ (38/100 : ℝ) := by
    calc (l:ℝ) ^ (12/100 : ℝ) ≤ (2 * (R:ℝ) ^ (31/10 : ℝ)) ^ (12/100 : ℝ) :=
          Real.rpow_le_rpow hl0.le h (by norm_num)
      _ = 2 ^ (12/100 : ℝ) * (R:ℝ) ^ (372/1000 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hR0.le]
          norm_num
      _ ≤ 2 ^ (1:ℝ) * (R:ℝ) ^ (38/100 : ℝ) := by
          exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
            (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)) (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_one]
  have e1 : (l:ℝ)⁻¹ * ((l:ℝ) ^ 3 * ((R:ℝ) / (l:ℝ) ^ 3) ^ (63/100 : ℝ)) =
      (R:ℝ) ^ (63/100 : ℝ) * (l:ℝ) ^ (-(1/100) : ℝ) * (l:ℝ) ^ (12/100 : ℝ) := by
    rw [Real.div_rpow hR0.le (by positivity), ← Real.rpow_natCast (l:ℝ) 3, ← Real.rpow_mul hl0.le,
      mul_assoc, ← Real.rpow_add hl0, ← Real.rpow_neg_one, div_eq_mul_inv, ← Real.rpow_neg hl0.le]
    calc _ = (R:ℝ) ^ (63/100 : ℝ) * ((l:ℝ) ^ (-1:ℝ) * ((l:ℝ) ^ ((3:ℕ):ℝ) *
          (l:ℝ) ^ (-(((3:ℕ):ℝ) * (63/100)) : ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hl0, ← Real.rpow_add hl0]
        norm_num
  have e2 : (R:ℝ) * ((R:ℝ) / l) ^ (1/100 : ℝ) =
      (R:ℝ) ^ (63/100 : ℝ) * (l:ℝ) ^ (-(1/100) : ℝ) * (R:ℝ) ^ (38/100 : ℝ) := by
    rw [Real.div_rpow hR0.le hl0.le, div_eq_mul_inv, ← Real.rpow_neg hl0.le, mul_right_comm,
      ← Real.rpow_add hR0]
    nth_rw 1 [← Real.rpow_one (R:ℝ)]
    rw [← mul_assoc, ← Real.rpow_add hR0]
    norm_num
  rw [e1, e2, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end Order

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
