module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Exponential

/-! The elementary inequalities behind the features of a mixture of exponentials,
section 2 of research/critical-state/work/moderate.md. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

variable {A κ b f h m : ℝ}

/-- The pairing of a feature with itself, divided by the weight of the edge. -/
theorem even_nonneg (hκ : A ^ 2 ≤ κ) (hf : 0 ≤ f) (hfA : f ≤ A) (hh : 0 ≤ h) (hhA : h ≤ A)
    (hm : 0 ≤ m) (hb : 32 * κ * b ^ 2 ≤ 1) :
    0 ≤ 1 + b ^ 2 / 4 * (f * h - f ^ 2 - h ^ 2) + b ^ 2 / 4 * m := by
  have h1 : f ^ 2 ≤ κ := (pow_le_pow_left₀ hf hfA 2).trans hκ
  have h2 : h ^ 2 ≤ κ := (pow_le_pow_left₀ hh hhA 2).trans hκ
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg b)
  have h5 := mul_nonneg (sq_nonneg b) (mul_nonneg hf hh)
  have h6 := mul_nonneg (sq_nonneg b) hm
  nlinarith

theorem even_le (hm : m ≤ κ) (hκ : 0 ≤ κ) :
    1 + b ^ 2 / 4 * (f * h - f ^ 2 - h ^ 2) + b ^ 2 / 4 * m ≤ Real.exp (κ * b ^ 2) := by
  have h1 := Real.add_one_le_exp (κ * b ^ 2)
  have h2 := mul_le_mul_of_nonneg_left hm (sq_nonneg b)
  have h3 : 0 ≤ b ^ 2 * (f ^ 2 + h ^ 2 - f * h) :=
    mul_nonneg (sq_nonneg b) (by nlinarith [sq_nonneg (f - h), sq_nonneg f, sq_nonneg h])
  have h4 := mul_nonneg hκ (sq_nonneg b)
  nlinarith

/-- The pairing of two features with opposite labels, divided by the weight of the edge. -/
theorem exp_le_odd (hκ : A ^ 2 ≤ κ) (hf : 0 ≤ f) (hfA : f ≤ A) (hh : 0 ≤ h) (hhA : h ≤ A)
    (hm : m ≤ κ) (hb : 32 * κ * b ^ 2 ≤ 1) :
    Real.exp (b * (f - h)) ≤ Real.exp (4 * κ * b ^ 2) *
      (1 + b * (f - h) + b ^ 2 / 4 * (f ^ 2 + h ^ 2 - f * h) - b ^ 2 / 4 * m) := by
  have hκ0 : 0 ≤ κ := (sq_nonneg A).trans hκ
  have h1 : (f - h) ^ 2 ≤ κ := (sq_le_sq' (by linarith) (by linarith)).trans hκ
  have h2 : (b * (f - h)) ^ 2 ≤ κ * b ^ 2 := by
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg b)
  have h3 := mul_le_mul_of_nonneg_left hm (sq_nonneg b)
  have h4 : 0 ≤ b ^ 2 * (f ^ 2 + h ^ 2 - f * h) :=
    mul_nonneg (sq_nonneg b) (by nlinarith [sq_nonneg (f - h), sq_nonneg f, sq_nonneg h])
  have h5 := mul_nonneg hκ0 (sq_nonneg b)
  set u := b * (f - h)
  set d := κ * b ^ 2
  have hd : d ≤ 1 / 32 := by linarith
  have hu : |u| ≤ 1 / 4 := by
    refine abs_le_of_sq_le_sq (h2.trans ?_) (by norm_num)
    linarith
  have hu' := abs_le.mp hu
  have hv : |u - 4 * d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h6 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hv)).2
  have h7 : (u - 4 * d) ^ 2 ≤ 3 * d := by nlinarith [sq_nonneg (u + 4 * d)]
  have h8 : Real.exp (u - 4 * d) ≤
      1 + u + b ^ 2 / 4 * (f ^ 2 + h ^ 2 - f * h) - b ^ 2 / 4 * m := by linarith
  calc Real.exp u = Real.exp (4 * κ * b ^ 2) * Real.exp (u - 4 * d) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le

/-- A large entry of the table is paid by its square. -/
theorem exp_le_large (hκ : A ^ 2 ≤ κ) (hf : 0 ≤ f) (hfA : f ≤ A) (hh : 0 ≤ h) (hhA : h ≤ A)
    (hb : 1 < 32 * κ * b ^ 2) : Real.exp (b * (f - h)) ≤ Real.exp (17 * κ * b ^ 2) := by
  refine Real.exp_le_exp.mpr ?_
  have h1 : (f - h) ^ 2 ≤ κ := (sq_le_sq' (by linarith) (by linarith)).trans hκ
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg b)
  nlinarith [sq_nonneg (b * (f - h) - 1)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
