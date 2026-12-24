module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exponential decay of a distribution function at the exponential levels gives a
power law at zero, road.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain


variable {F : ℝ → ℝ} {M c : ℝ} {r₀ : ℕ}

theorem exists_power (hM : 0 < M) (hc : 0 < c) (r₀ : ℕ) : ∃ C b : ℝ, 0 < b ∧ b < 1 ∧
    ∀ F : ℝ → ℝ, Monotone F → (∀ t, F t ≤ 1) →
      (∀ r : ℕ, r₀ ≤ r → F (Real.exp (-(M * r))) ≤ 3 * Real.exp (-(c * r))) →
        ∀ t, 0 < t → F t ≤ C * t ^ b := by
  let b := min (c / M) (1/2)
  have hb : 0 < b := lt_min (div_pos hc hM) (by norm_num)
  let C := 3 * Real.exp c + Real.exp (M * (r₀ + 1) * b) + 1
  refine ⟨C, b, hb, (min_le_right _ _).trans_lt (by norm_num), fun F hF h1 h t ht => ?_⟩
  have htb : 0 < t ^ b := Real.rpow_pos_of_pos ht b
  have hp1 := Real.exp_pos c
  have hp2 := Real.exp_pos (M * (r₀ + 1) * b)
  rcases le_or_gt 1 t with h1t | h1t
  · refine (h1 t).trans ?_
    have h2 : 1 ≤ t ^ b := Real.one_le_rpow h1t hb.le
    nlinarith only [h2, hp1, hp2]
  have hl : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht h1t)
  have hpow : t ^ b = Real.exp (-(-Real.log t * b)) := by
    rw [Real.rpow_def_of_pos ht]
    congr 1
    ring
  let r := ⌊-Real.log t / M⌋₊
  have hr1 : (r:ℝ) ≤ -Real.log t / M := Nat.floor_le (by positivity)
  have hr2 : -Real.log t / M < r + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hM] at hr1
  rw [div_lt_iff₀ hM] at hr2
  rcases le_or_gt r₀ r with hr | hr
  · have h3 : t ≤ Real.exp (-(M * r)) := by
      rw [← Real.log_le_iff_le_exp ht]
      linarith only [hr1]
    refine (hF h3).trans ((h r hr).trans ?_)
    have h4 : Real.exp (-(c * r)) ≤ Real.exp c * t ^ b := by
      rw [hpow, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h5 : -Real.log t * b ≤ -Real.log t * (c / M) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hl.le
      have h6 : -Real.log t * (c / M) ≤ c * (r + 1) := by
        rw [mul_div_assoc', div_le_iff₀ hM]
        have := mul_le_mul_of_nonneg_left hr2.le hc.le
        linarith only [this]
      linarith only [h5, h6]
    have h7 : 0 ≤ Real.exp (M * (r₀ + 1) * b) * t ^ b := by positivity
    simp only [C]
    linarith only [h4, h7, htb]
  · refine (h1 t).trans ?_
    have h3 : 1 ≤ Real.exp (M * (r₀ + 1) * b) * t ^ b := by
      rw [hpow, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have h4 : (r:ℝ) + 1 ≤ r₀ + 1 := by
        have : (r:ℝ) ≤ r₀ := by exact_mod_cast hr.le
        linarith only [this]
      have h5 := mul_le_mul_of_nonneg_right (hr2.le.trans (mul_le_mul_of_nonneg_right h4 hM.le)) hb.le
      linarith only [h5]
    have h6 : 0 ≤ Real.exp c * t ^ b := by positivity
    simp only [C]
    linarith only [h3, h6, htb]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
