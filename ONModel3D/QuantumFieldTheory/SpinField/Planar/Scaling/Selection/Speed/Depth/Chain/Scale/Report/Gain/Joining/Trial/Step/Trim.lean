module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Posterior

/-! Second moment estimates for the values and frequency of discarded readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset
open UniqueCFT.Report (Law)
open scoped Classical

/-- Discard an outlying reading before taking either sampled mean. -/
def trim (B x : ℝ) : ℝ := if |x| ≤ B then x else 0

/-- Indicator that a reading was discarded. -/
def overflow (B x : ℝ) : ℝ := if |x| ≤ B then 0 else 1

variable {B C x : ℝ} {Ω : Type} [Fintype Ω] {p : Law Ω} {f : Ω → ℝ}

theorem trim_eq (h : |x| ≤ B) : trim B x = x := ite_eq_left h

theorem trim_bound (hB : 0 ≤ B) (x : ℝ) : |trim B x| ≤ B := by
  unfold trim
  split
  · assumption
  rwa [abs_zero]

theorem overflow_nonneg (B x : ℝ) : 0 ≤ overflow B x := ite_nonneg le_rfl zero_le_one

theorem overflow_one (B x : ℝ) : overflow B x ≤ 1 := by
  unfold overflow
  split
  · exact zero_le_one
  exact le_rfl

theorem trim_moment (hB : 0 < B) (h : p.mean (fun x => |f x|^2) ≤ C) :
    p.mean (fun x => |trim B (f x) - f x|) ≤ C/B := by
  rw [le_div_iff₀ hB,← p.mean_mul_const]
  refine (p.mean_mono ?_).trans h
  intro x
  unfold trim
  split
  · rw [sub_self,abs_zero,zero_mul]
    exact sq_nonneg _
  next hx =>
    rw [zero_sub,abs_neg,sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hx) (abs_nonneg _)

theorem overflow_moment (hB : 0 < B) (h : p.mean (fun x => |f x|^2) ≤ C) :
    p.mean (overflow B ∘ f) ≤ C/B^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hB),← p.mean_mul_const]
  refine (p.mean_mono ?_).trans h
  intro x
  dsimp only [Function.comp_apply,overflow]
  split
  · rw [zero_mul]
    exact sq_nonneg _
  next hx =>
    rw [one_mul]
    exact pow_le_pow_left₀ hB.le (le_of_not_ge hx) _

variable {Y Θ : Type} [Fintype Y] [Fintype Θ]

theorem mean_triangle {r f g k : Y → ℝ} (hr : ∀ y, 0 ≤ r y)
    (hf : ∑ y, r y * |f y - g y| ≤ B) (hg : ∑ y, r y * |g y - k y| ≤ C) :
    ∑ y, r y * |f y - k y| ≤ B + C := by
  refine le_trans ?_ (add_le_add hf hg)
  rw [← sum_add_distrib]
  exact sum_le_sum fun y _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hr y)

theorem phase_gap (θ : Law Θ) (r : Y → ℝ) (hr : ∀ y, 0 ≤ r y)
    (f g : Θ → Y → ℝ) (h : ∀ t, ∑ y, r y * |f t y - g t y| ≤ B) :
    ∑ y, r y * |θ.mean (fun t => f t y) - θ.mean (fun t => g t y)| ≤ B := by
  simpa only [Law.mean_sub] using phase_error θ r hr (fun t y => f t y - g t y) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
