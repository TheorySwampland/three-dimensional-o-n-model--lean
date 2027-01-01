module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Interpolate a real density moment between the absolute first moment and two coarse integer moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Moment

open Finset Real
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω : Type} [Fintype Ω] {p : Law Ω} {f g : Ω → ℝ}
    {u r D H δ : ℝ} {m : ℕ}

theorem pointwise (hu : 1 ≤ u) (hm : 2*u ≤ m) (x y : ℝ) :
    (|x-y|^u)^2 ≤ |x-y| * (1 + 2^m * (|x|^m + |y|^m)) := by
  rw [← Real.rpow_mul_natCast (abs_nonneg _)]
  push_cast
  rcases le_total |x-y| 1 with h|h
  · rcases (abs_nonneg (x-y)).eq_or_lt with hz|hz
    · rw [← hz,Real.zero_rpow (by linarith : u*2 ≠ 0),zero_mul]
    have h₁ : |x-y|^(u*2) ≤ |x-y|^(1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hz h (by linarith)
    rw [Real.rpow_one] at h₁
    exact h₁.trans (le_mul_of_one_le_right (abs_nonneg _) (by
      exact le_add_of_nonneg_right (by positivity)))
  have h₁ := Real.rpow_le_rpow_of_exponent_le h (by linarith : u*2 ≤ (m:ℝ))
  rw [Real.rpow_natCast] at h₁
  refine h₁.trans (le_trans ?_ (le_mul_of_one_le_left (by positivity) h))
  have ht : |x-y| ≤ 2*max |x| |y| := by
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (pow_le_pow_left₀ (abs_nonneg _) ht m).trans (le_add_of_nonneg_of_le one_pos.le ?_)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total |x| |y| with h'|h'
  · rw [max_eq_right h']
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h']
  exact le_add_of_nonneg_right (by positivity)

theorem square (p : Law Ω) (hu : 1 ≤ u) (hm : 2*u ≤ m) (f g : Ω → ℝ) :
    (p.mean (fun y => |f y-g y|^u))^2 ≤
      p.mean (fun y => |f y-g y|) *
      (1+2^m*(p.mean (fun y => |f y|^m) + p.mean (fun y => |g y|^m))) := by
  have he : 1+2^m*(p.mean (fun y => |f y|^m) + p.mean (fun y => |g y|^m)) =
      p.mean (fun y => 1+2^m*(|f y|^m+|g y|^m)) := by
    rw [Law.mean_add,Law.mean_const_mul,Law.mean_add]
    simp [Law.mean,p.total]
  rw [he]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x _ => mul_nonneg (p.positive x).le (abs_nonneg _))
    (fun x _ => mul_nonneg (p.positive x).le (by positivity)) ?_
  intro y _
  rw [mul_pow,mul_mul_mul_comm (p.mass y) _ (p.mass y),← sq]
  exact mul_le_mul_of_nonneg_left (pointwise hu hm _ _) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice.Moment
end
