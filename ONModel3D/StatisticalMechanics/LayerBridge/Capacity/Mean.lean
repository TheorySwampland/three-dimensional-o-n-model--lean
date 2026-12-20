module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Model
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! Normalized expectations in the two-source estimates of ising-ii/center.md,
lines 20–44 and os/vector/shell.md, lines 29–44. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open MeasureTheory LeeYang

variable {I : Type*} [Fintype I] {N : ℕ+} {H F G : (I → Spin N) → ℝ}

private theorem integrable_weighted (hF : Continuous F) (hH : Continuous H) :
    Integrable (fun σ => F σ * Real.exp (H σ)) (prior I N) :=
  (hF.mul hH.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mean_add (H : (I → Spin N) → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hH : Continuous H) : mean H (fun σ => F σ + G σ) = mean H F + mean H G := by
  simp only [mean, add_mul, integral_add (integrable_weighted hF hH)
    (integrable_weighted hG hH), add_div]

theorem mean_sub (H : (I → Spin N) → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hH : Continuous H) : mean H (fun σ => F σ - G σ) = mean H F - mean H G := by
  simp only [mean, sub_mul, integral_sub (integrable_weighted hF hH)
    (integrable_weighted hG hH), sub_div]

theorem mean_const_mul (H F : (I → Spin N) → ℝ) (t : ℝ) :
    mean H (fun σ => t * F σ) = t * mean H F := by
  simp only [mean, mul_assoc, integral_const_mul, mul_div_assoc]

theorem mean_neg (H F : (I → Spin N) → ℝ) :
    mean H (fun σ => -F σ) = -mean H F := by
  simp only [mean, neg_mul, integral_neg, neg_div]

theorem mean_const (hH : Continuous H) (t : ℝ) : mean H (fun _ => t) = t := by
  rw [mean, integral_const_mul]
  exact mul_div_cancel_right₀ _ (LeeYang.partition_pos hH).ne'

theorem mean_mono (hH : Continuous H) (hF : Continuous F) (hG : Continuous G)
    (h : ∀ σ, F σ ≤ G σ) : mean H F ≤ mean H G :=
  div_le_div_of_nonneg_right (integral_mono (integrable_weighted hF hH)
    (integrable_weighted hG hH) fun σ => mul_le_mul_of_nonneg_right (h σ)
      (Real.exp_pos _).le) (LeeYang.partition_pos hH).le

theorem mean_le (hH : Continuous H) (hF : Continuous F) {M : ℝ} (hf : ∀ σ, F σ ≤ M) :
    mean H F ≤ M :=
  (mean_mono hH hF continuous_const hf).trans_eq (mean_const hH M)

theorem abs_mean_le (hH : Continuous H) (hF : Continuous F) {M : ℝ} (hf : ∀ σ, |F σ| ≤ M) :
    |mean H F| ≤ M := by
  refine abs_le.mpr ⟨?_, mean_le hH hF (fun σ => (abs_le.mp (hf σ)).2)⟩
  exact (mean_const hH (-M)).symm.trans_le
    (mean_mono hH continuous_const hF (fun σ => (abs_le.mp (hf σ)).1))

theorem sq_mean_le (hH : Continuous H) (hF : Continuous F) :
    (mean H F)^2 ≤ mean H (fun σ => F σ ^ 2) := by
  let m := mean H F
  have hl : Continuous (fun σ => 2 * m * F σ) := continuous_const.mul hF
  have h : mean H (fun σ => 2 * m * F σ - m^2) ≤ mean H (fun σ => F σ^2) :=
    mean_mono hH (hl.sub continuous_const) (hF.pow 2)
      (fun σ => by linarith only [sq_nonneg (F σ - m)])
  rw [mean_sub H hl continuous_const hH, mean_const_mul, mean_const hH] at h
  unfold m at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
