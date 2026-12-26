module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Radius
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Uniform bounds for the first two derivatives of the logarithmic radii
and of the logarithmic coordinate Jacobian. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open Set Real

/-- `g` is the logarithmic derivative of `f`. -/
structure LogBound (b : ℝ) (f g : ℝ → ℝ) : Prop where
  pos : ∀ z, 0 < f z
  deriv : ∀ z, HasDerivAt (fun t => log (f t)) (g z) z
  first_le : ∀ z, |g z| ≤ scale b
  second_le : ∀ z, ∃ h, HasDerivAt g h z ∧ |h| ≤ 2 * scale b ^ 2

def logRadiusSlope (b d z : ℝ) : ℝ := speed b d z / radius b d z

def logComplementSlope (b d z : ℝ) : ℝ := -(speed b d z / (d - radius b d z))

def logSpeedSlope (b d z : ℝ) : ℝ := phiD b d (radius b d z)

variable {b d : ℝ}

theorem abs_logRadiusSlope_le (hb : 0 < b) (hd : 0 < d) (z : ℝ) :
    |logRadiusSlope b d z| ≤ scale b := by
  have h := radius_mem hb hd z
  rw [logRadiusSlope, abs_of_pos (div_pos (speed_pos hb hd z) h.1)]
  exact ((div_le_iff₀ h.1).mpr (phi_le_left_mul hb (Ioo_subset_Icc_self h))).trans
    (two_div_le_scale hb)

theorem abs_logSpeedSlope_le (hb : 0 < b) (hd : 0 < d) (z : ℝ) :
    |logSpeedSlope b d z| ≤ scale b :=
  abs_phiD_le hb (Ioo_subset_Icc_self (radius_mem hb hd z))

theorem hasDerivAt_logRadiusSlope (hb : 0 < b) (hd : 0 < d) (z : ℝ) :
    HasDerivAt (logRadiusSlope b d)
      (logSpeedSlope b d z * logRadiusSlope b d z - logRadiusSlope b d z ^ 2) z := by
  have h := (radius_mem hb hd z).1
  apply ((hasDerivAt_speed hb hd z).div (hasDerivAt_radius hb hd z) h.ne').congr_deriv
  unfold logRadiusSlope logSpeedSlope accel
  field_simp

theorem log_radius (hb : 0 < b) (hd : 0 < d) :
    LogBound b (radius b d) (logRadiusSlope b d) where
  pos z := (radius_mem hb hd z).1
  deriv z := (hasDerivAt_radius hb hd z).log (radius_mem hb hd z).1.ne'
  first_le := abs_logRadiusSlope_le hb hd
  second_le z := by
    refine ⟨_, hasDerivAt_logRadiusSlope hb hd z, (abs_sub _ _).trans ?_⟩
    rw [abs_mul, abs_sq, two_mul]
    have h := abs_logRadiusSlope_le hb hd z
    refine add_le_add ?_ (sq_le_sq.mpr (h.trans (le_abs_self _)))
    rw [sq]
    exact mul_le_mul (abs_logSpeedSlope_le hb hd z) h (abs_nonneg _) (scale_pos hb).le

theorem log_complement (hb : 0 < b) (hd : 0 < d) :
    LogBound b (fun z => d - radius b d z) (logComplementSlope b d) := by
  have hf : (fun z => d - radius b d z) = fun z => radius b d (-z) :=
    funext fun z => (radius_neg hb hd z).symm
  have hg : logComplementSlope b d = fun z => -logRadiusSlope b d (-z) := by
    funext z
    rw [logComplementSlope, logRadiusSlope, radius_neg hb hd, speed_neg hb hd]
  rw [hf, hg]
  have h := log_radius hb hd
  refine ⟨fun z => h.pos _, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · simpa only [Function.comp_def, mul_neg, mul_one] using!
      (h.deriv (-z)).comp z (h := fun t => -t) (hasDerivAt_id' z).neg
  · rw [abs_neg]
    exact h.first_le _
  · obtain ⟨v, hv, hb'⟩ := h.second_le (-z)
    refine ⟨v, ?_, hb'⟩
    simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using!
      (hv.comp z (h := fun t => -t) (hasDerivAt_id' z).neg).neg

theorem log_speed (hb : 0 < b) (hd : 0 < d) :
    LogBound b (speed b d) (logSpeedSlope b d) where
  pos := speed_pos hb hd
  deriv z := by
    apply ((hasDerivAt_speed hb hd z).log (speed_pos hb hd z).ne').congr_deriv
    rw [accel, mul_div_cancel_right₀ _ (speed_pos hb hd z).ne', logSpeedSlope]
  first_le := abs_logSpeedSlope_le hb hd
  second_le z := by
    refine ⟨_, (hasDerivAt_phiD b d _).comp z (hasDerivAt_radius hb hd z), ?_⟩
    rw [abs_mul]
    have h := abs_phiDD_le hb (Ioo_subset_Icc_self (radius_mem hb hd z))
    exact ((mul_le_of_le_one_right (abs_nonneg _) (abs_speed_le hb hd z)).trans h).trans
      (by linarith [sq_nonneg (scale b)])

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
