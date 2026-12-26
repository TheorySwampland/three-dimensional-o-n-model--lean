module

public import ONModel3D.StatisticalMechanics.Susceptibility.Parameter.Power

/-! Compare the time window to the width and absorb the far terms in the
fourth power of the ratio of the width to the band scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Parameter

open Annulus (width)

variable {s a : ℝ} {n : ℕ}

theorem width_sq (hl : 0 < Real.log s) :
    width s ^ 2 = s ^ 2 * (Real.log s)⁻¹ := by
  rw [width, div_pow, Real.sq_sqrt hl.le, div_eq_mul_inv]

theorem width_eq (hl : 0 < Real.log s) : s ^ 2 * (s / Real.log s) = s * width s ^ 2 := by
  rw [width_sq hl, div_eq_mul_inv]
  ring

theorem width_lower (hl : 0 < Real.log s) (he : ε s ≤ (Real.log s)⁻¹) :
    s ^ 2 * ε s ≤ width s ^ 2 := by
  rw [width_sq hl]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem weak_le (hs : 0 < s) (hl : 0 < Real.log s) (he : ε s ≤ (Real.log s)⁻¹)
    (ha : 0 < a) (ha' : a ≤ s) : ε s ≤ (width s / a) ^ 2 := by
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos ha), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ha' 2)
    (ε_pos hs).le).trans (width_lower hl he)

theorem time_le (hs : 0 < s) (hl : 0 < Real.log s)
    (he : ε s ≤ (Real.log s)⁻¹) (he' : ε s ≤ 1/2)
    (hn : (n : ℝ) ≤ s ^ (49/50 : ℝ)) : 2 * n ≤ width s := by
  have hp := ε_pos hs
  have hw : 0 < width s := div_pos hs (Real.sqrt_pos.mpr hl)
  rw [upper_eq hs] at hn
  calc
    _ ≤ 2 * (s * ε s ^ 2) := mul_le_mul_of_nonneg_left hn zero_le_two
    _ = s * ε s * (2 * ε s) := by ring
    _ ≤ s * ε s := mul_le_of_le_one_right (by positivity) (by linarith only [he'])
    _ ≤ width s := by
      rw [← sq_le_sq₀ (by positivity : 0 ≤ s * ε s) hw.le, mul_pow]
      exact (mul_le_mul_of_nonneg_left (by nlinarith only [hp, he'] : ε s ^ 2 ≤ ε s)
        (sq_nonneg s)).trans (width_lower hl he)

/-- A common upper bound for the two errors before the band ratio is inserted. -/
theorem auxiliary_le (hs : 0 < s) (hl : 0 < Real.log s) (he : ε s ≤ (Real.log s)⁻¹) :
    v s ^ 2 * s ^ 3 * ε s ^ 3 ≤ v s ^ 2 * s * width s ^ 2 * ε s ^ 2 := by
  calc
    _ = v s ^ 2 * s * (s ^ 2 * ε s) * ε s ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (width_lower hl he) (by positivity)) (sq_nonneg _)

theorem ratio_le (hs : 0 < s) (hl : 0 < Real.log s) (he : ε s ≤ (Real.log s)⁻¹)
    (ha : 0 < a) (ha' : a ≤ s) :
    v s ^ 2 * s ^ 3 * ε s ^ 3 ≤ v s ^ 2 * s * width s ^ 2 * (width s / a) ^ 4 := by
  refine (auxiliary_le hs hl he).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  exact pow_le_pow_left₀ (ε_pos hs).le (weak_le hs hl he ha ha') 2

theorem slice_le (hs : 1 ≤ s) (hl : 0 < Real.log s) (he : ε s ≤ (Real.log s)⁻¹)
    (he' : ε s ≤ 1) (hn : s ^ (24/25 : ℝ) ≤ (n : ℝ)) :
    s ^ (11/3 : ℝ) * (s ^ 2 / (n : ℝ) ^ 3) ≤ s * width s ^ 2 := by
  have hp := zero_lt_one.trans_le hs
  have hw := (tail_le hs hn).trans (auxiliary_le hp hl he)
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  calc
    _ = (s ^ (11/3 : ℝ) * v s ^ 2) * (s * width s ^ 2 * ε s ^ 2) := by ring
    _ ≤ s * width s ^ 2 * ε s ^ 2 := mul_le_of_le_one_left (by positivity) (v_mass_le hs)
    _ ≤ s * width s ^ 2 := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (ε_pos hp).le he')

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Parameter
end
