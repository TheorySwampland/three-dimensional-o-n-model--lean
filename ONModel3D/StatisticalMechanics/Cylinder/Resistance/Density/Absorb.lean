module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density.Sparse
import Mathlib.Tactic

/-! Both endpoint searches cost a cubic factor. The growth margin
in the block length absorbs both of them without changing the
threshold used in the local price. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density.Rate

open Filter

variable {β c C W a A D : ℝ} (R : Rate β c C W)

theorem late : Tendsto (fun s : ℕ => R.d*s) atTop atTop :=
  tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_left s (by have := R.length; omega)) tendsto_id

theorem small (ha : 0 < a) :
    ∀ᶠ s : ℕ in atTop, Real.exp (-(R.τ * (↑(R.d*s):ℝ))) ≤ a/8 := by
  have h := (tendsto_natCast_atTop_atTop.comp R.late).const_mul_atTop R.truncate
  exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).eventually_le_const
    (div_pos ha (by norm_num))

private theorem cubic (s : ℕ) :
    (s:ℝ)^3 * Real.exp (-(64*R.Z*s)) ≤ Real.exp (-(16*R.Z*s)) := by
  have hs : (s:ℝ) ≤ Real.exp s := (lt_add_one _).le.trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 3)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) s,
    mul_le_mul_of_nonneg_right R.positive (Nat.cast_nonneg s : (0:ℝ) ≤ s)]

private theorem block (hA : 0 < A) (hD : 0 < D) (s : ℕ) :
    A * Real.exp (-c*(↑(R.d*s):ℝ)) + D * Real.exp (-64*(↑(R.d*s):ℝ)) +
      (↑(R.d*s):ℝ)^3 * Real.exp (-(64*(↑(R.d*s):ℝ))) ≤
      (A + D + (R.d:ℝ)^3) * Real.exp (-(16*R.Z*s)) := by
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hz := mul_nonneg (zero_le_one.trans R.positive) hs
  have h₁ := mul_le_mul_of_nonneg_right R.decay hs
  have h₂ := mul_le_mul_of_nonneg_right R.large hs
  rw [Nat.cast_mul,mul_pow,mul_assoc ((R.d:ℝ)^3),add_mul,add_mul]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ hA.le)
    (mul_le_mul_of_nonneg_left ?_ hD.le)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [Real.exp_le_exp]
    linarith only [hz,h₁]
  · rw [Real.exp_le_exp]
    linarith only [hz,h₂]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (R.cubic s)
  rw [Real.exp_le_exp]
  linarith only [h₂]

theorem absorb (hA : 0 < A) (hD : 0 < D) (B F s : ℕ) :
    (B:ℝ) * (A * Real.exp (-c*(↑(R.d*s):ℝ)) + D * Real.exp (-64*(↑(R.d*s):ℝ)) +
      (↑(R.d*s):ℝ)^3 * Real.exp (-(64*(↑(R.d*s):ℝ)))) +
      F * ((s:ℝ)^3 * Real.exp (-(64*R.Z*s))) ≤
      (B * (A + D + (R.d:ℝ)^3) + F + 1) * Real.exp (-(16*R.Z*s)) := by
  refine (add_le_add (mul_le_mul_of_nonneg_left (R.block hA hD s) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (R.cubic s) (Nat.cast_nonneg _))).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (lt_add_one _).le (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density.Rate
