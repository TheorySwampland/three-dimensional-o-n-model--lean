module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Even.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex

/-! # The complex strip bound for the even peak -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

private theorem cos_norm (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_two]
  calc
    _ ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 :=
      div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
    _ ≤ _ := by
      rw [Complex.norm_exp_mul_I, Complex.norm_exp_mul_I, Complex.neg_im, neg_neg]
      apply (div_le_iff₀ zero_lt_two).2
      rw [mul_two]
      exact add_le_add (Real.exp_le_exp.mpr (neg_le_abs _)) (Real.exp_le_exp.mpr (le_abs_self _))

private theorem sin_norm (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| * ‖z‖ := by
  let S : Set ℂ := {w | w.im ≤ |z.im|} ∩ {w | -|z.im| ≤ w.im}
  have hS : Convex ℝ S := (convex_halfSpace_im_le _).inter (convex_halfSpace_im_ge _)
  have h0 : (0 : ℂ) ∈ S := by
    change (0 : ℂ).im ≤ |z.im| ∧ -|z.im| ≤ (0 : ℂ).im
    rw [Complex.zero_im]
    exact ⟨abs_nonneg _, neg_nonpos.mpr (abs_nonneg _)⟩
  have hz : z ∈ S := by
    change z.im ≤ |z.im| ∧ -|z.im| ≤ z.im
    exact ⟨le_abs_self _, neg_abs_le _⟩
  have hcos (w : ℂ) (hw : w ∈ S) : ‖Complex.cos w‖ ≤ Real.exp |z.im| :=
    (cos_norm w).trans (Real.exp_le_exp.mpr (abs_le.mpr ⟨hw.2, hw.1⟩))
  have hs := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (Complex.hasDerivAt_sin w).hasDerivWithinAt) hcos hS h0 hz
  simpa only [Complex.sin_zero, sub_zero] using hs

theorem peak_bound (z : ℂ) : ‖peak z‖ ≤ Real.exp (2 * |z.im|) := by
  by_cases hz : z = 0
  · simp [hz]
  · calc
      ‖peak z‖ = (‖Complex.sin z‖ / ‖z‖)^2 := by rw [peak_of_ne hz, norm_pow, norm_div]
      _ ≤ (Real.exp |z.im|)^2 :=
        pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (norm_nonneg _))
          ((div_le_iff₀ (norm_pos_iff.mpr hz)).2 (sin_norm z)) 2
      _ = _ := by rw [two_mul, Real.exp_add, pow_two]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
