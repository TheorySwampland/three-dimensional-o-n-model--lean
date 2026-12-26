module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Triangle

/-! A second-difference test in time, and its density relative to a one-step difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

def jump (t : ℝ) := 2 - 2 * Real.cos t

def diff (m : ℕ) : ℕ →₀ ℝ := Finsupp.single 0 2 - Finsupp.single m 2

def test (m : ℕ) : ℕ →₀ ℝ := (2*(m : ℝ))⁻¹ • ((4 : ℝ) • diff m - diff (2*m))

def slow (m : ℕ) (t : ℝ) := mode m t * jump (m*t) / (2*m)

theorem form_diff (r : ℕ → ℝ) (m : ℕ) :
    form r (diff m) = 2 * (r 0 - r m) := by
  rw [diff,map_sub,form_single,form_single,mul_sub]

theorem form_test (r : ℕ → ℝ) (m : ℕ) :
    form r (test m) = (4*form r (diff m) - form r (diff (2*m))) / (2*m) := by
  simp only [test,map_smul,map_sub,smul_eq_mul,div_eq_inv_mul]

theorem wave_diff (m : ℕ) (t : ℝ) : wave (diff m) t = jump (m*t) := by
  rw [wave_eq,form_diff]
  simp only [Nat.cast_zero,zero_mul,Real.cos_zero,jump]
  ring

theorem wave_test (m : ℕ) (t : ℝ) :
    wave (test m) t = jump (m*t)^2 / (2*m) := by
  rw [wave_eq,form_test,← wave_eq,← wave_eq,wave_diff,wave_diff]
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  unfold jump
  rw [Real.cos_two_mul]
  ring

theorem jump_nonneg (t : ℝ) : 0 ≤ jump t := by
  unfold jump
  linarith only [Real.cos_le_one t]

theorem jump_le (t : ℝ) : jump t ≤ 4 := by
  unfold jump
  linarith only [Real.neg_one_le_cos t]

theorem wave_test_nonneg (m : ℕ) (t : ℝ) : 0 ≤ wave (test m) t := by
  rw [wave_test]
  positivity

theorem wave_test_le (m : ℕ) (t : ℝ) : wave (test m) t ≤ 8 / m := by
  rw [wave_test, show 8 / (m : ℝ) = 4^2 / (2*m) by ring]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (jump_nonneg _) (jump_le _) 2) (by positivity)

theorem continuous_slow (m : ℕ) : Continuous (slow m) := by
  unfold slow jump
  exact ((continuous_mode _).mul (by fun_prop)).div_const _

theorem slow_nonneg (m : ℕ) (t : ℝ) : 0 ≤ slow m t :=
  div_nonneg (mul_nonneg (mode_nonneg _ _) (jump_nonneg _)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
