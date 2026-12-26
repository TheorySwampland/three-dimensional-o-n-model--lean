module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure.Input

/-! Choose the dyadic scale between one and two times the target power.
After normalization the error still has positive exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure

open Five.Closure (p slack p_gt scale scale_pos)
open Moderate.Closure (eventually_small exists_scale)

variable {t C : ℝ} {l : ℕ}

theorem normal {x y : ℝ} (hC : 0 < C) (ht : 0 < t) (hw : t^width ≤ scale l t)
    (hx : 16*p*4^l * (t^2 / 2 * x) ≤ (1 + 12*slack) * ((scale l t)^2 / 2 * y) + C*t^power) :
    x ≤ gain * y + (p*C/2) * t^(power-2*width) := by
  have hp := zero_lt_one.trans p_gt
  have hw₀ := scale_pos l ht
  have hd : (scale l t)^2 = 4^l * (2*p*t)^2 := by
    rw [scale,mul_pow,← pow_mul,mul_comm l,pow_mul]
    norm_num
  have h₁ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ p / (2*(scale l t)^2))
  have hl : p / (2*(scale l t)^2) * (16*p*4^l * (t^2 / 2 * x)) = x := by
    rw [hd]; field_simp; ring
  have hr : p / (2*(scale l t)^2) * ((1 + 12*slack) * ((scale l t)^2 / 2 * y)) = gain * y := by
    rw [gain]; field_simp; ring
  rw [hl,mul_add,hr] at h₁
  refine h₁.trans (add_le_add le_rfl ?_)
  rw [Real.rpow_sub ht,mul_comm (2:ℝ) width,Real.rpow_mul ht.le,Real.rpow_two]
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  calc
    _ = p*C/2 * t^power / (scale l t)^2 := by ring
    _ ≤ _ := by gcongr

theorem choose {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) : ∃ t₀ > (0:ℝ), ∀ t : ℝ, 0 < t → t < t₀ →
    ∃ l, t^b ≤ scale l t ∧ scale l t ≤ 2*t^b ∧ scale l t ≤ 1 := by
  have hp := zero_lt_one.trans p_gt
  obtain ⟨T,hT,ha⟩ := eventually_small hb (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨U,hU,hb⟩ := eventually_small (sub_pos.mpr hb₁) (by positivity : 0 < 1/(2*p))
  refine ⟨min T U,lt_min hT hU,fun t ht h => ?_⟩
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp h
  have h₁ := ha t ht ht₁
  have h₂ := hb t ht ht₂
  have h₃ : 2*p*t ≤ t^b := by
    rw [Real.rpow_sub ht,Real.rpow_one,div_le_div_iff₀ (by positivity) (by positivity)] at h₂
    simpa only [mul_comm t,one_mul] using h₂
  obtain ⟨l,hl,hu⟩ := exists_scale (by positivity) h₃
  exact ⟨l,hl,hu,hu.trans (by linarith)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure
end
