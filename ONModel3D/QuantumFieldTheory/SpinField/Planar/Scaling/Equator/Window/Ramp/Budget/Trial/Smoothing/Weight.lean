module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Definition
import Mathlib.Tactic.Positivity

/-! Pointwise and total absolute bounds for the signed kernel. The
same constant works for every averaging length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing

open Finset StatisticalMechanics

variable {b s : ℕ} {x : Site}

theorem outside (h : x ∉ box (b*s)) : w b s x = 0 := by
  rw [w,sum_eq_zero,mul_zero]
  exact fun k hk => ite_eq_right (fun hx => h (copies_subset s (mem_range.mp hk) hx))

theorem weighted (b s : ℕ) (x : Site) :
    |w b s x| ≤ ((box (s-1)).card:ℝ)⁻¹ *
      ∑ k ∈ range b, if x ∈ copies s k then |coefficient b k| else 0 := by
  rw [w,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ ((box (s-1)).card:ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [abs_ite,abs_zero] using
    (abs_sum_le_sum_abs (fun k => if x ∈ copies s k then coefficient b k else 0) (range b))

theorem weight (b : ℕ) (hs : 1 ≤ s) (x : Site) :
    |w b s x| ≤ mass b / (s:ℝ)^3 := by
  rw [div_eq_inv_mul]
  refine (weighted ..).trans (mul_le_mul ?_ ?_ ?_ (by positivity))
  · simpa only [one_div] using one_div_le_one_div_of_le
      (by positivity : (0:ℝ) < (s:ℝ)^3) (size hs)
  · refine le_trans (sum_le_sum fun k hk => ?_) (mass_bound b)
    split <;> simp
  exact sum_nonneg fun _ _ => by split <;> simp

theorem total (b : ℕ) (hs : 1 ≤ s) :
    (∑ x ∈ box (b*s), |w b s x|) ≤ mass b := by
  refine le_trans (sum_le_sum (fun x _ => weighted b s x)) ?_
  rw [← mul_sum,sum_comm]
  refine le_trans (le_of_eq ?_) (mass_bound b)
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have h : (box (b*s)).filter (· ∈ copies s k) = copies s k := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp fun hx => copies_subset s (mem_range.mp hk) hx)
  rw [← sum_filter,h,sum_const,copies_card,nsmul_eq_mul,inv_mul_cancel_left₀ (card_pos hs).ne']

theorem point (b : ℕ) (hs : 1 ≤ s) (f : Site → ℝ) :
    |K b s f| ≤ mass b / (s:ℝ)^3 * ∑ x ∈ box (b*s), |f x| := by
  rw [K,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (weight b hs x) (abs_nonneg _)



end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
end
