module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Pairing
import Mathlib.Tactic

/-! The omitted frequencies satisfy the same uniform comparison as the retained finite-volume spectrum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}
open Excess (lower upper)
open Real

theorem omitted_height (hr : 0 < r) (hk : ¬ fundamental L r k) :
    √(L.val : ℝ) ≤ 2 * height k ^ 2 := by
  have h₁ : (1:ℝ) ≤ L.val := by exact_mod_cast L.pos
  have h₂ : √(L.val : ℝ) ≤ L.val := Real.sqrt_le_iff.mpr ⟨(width_pos L).le,by
    simpa only [sq] using (le_mul_of_one_le_right (width_pos L).le h₁)⟩
  have h₃ : (L.val:ℝ) ≤ height k * 2 := le_of_not_gt fun h => hk (fundamental_of_height hr h)
  have h₄ := le_mul_of_one_le_right (height_pos k).le (height_ge k)
  linarith only [h₂,h₃,h₄]

theorem outside_compare {C b : ℝ} (hC : 0 ≤ C) (hb : 1 ≤ b) (hr : 0 < r) (ht : 0 < t)
    (hbt : 1 ≤ b * t) (i : Fin N) (f : Frequency → ℝ)
    (h : fundamental L r k → |f k - target r t i k| ≤ C / Real.sqrt L.val ∧
      |f k| ≤ C * b / height k ^ 2) :
    let M := (C + 2 * (r:ℝ)^2)*b
    |restricted L r f k - target r t i k| ≤ M / √L.val ∧
      |restricted L r f k| + |target r t i k| ≤ M / height k ^ 2 := by
  intro M
  have hb' := zero_lt_one.trans_le hb
  have hl := width_pos L
  have hv := (target_le r ht i k).trans (propagator_le hr hb ht hbt k)
  have hm : C * b + (r:ℝ)^2 * b ≤ M := by
    unfold M
    linarith only [mul_nonneg (sq_nonneg (r:ℝ)) hb'.le]
  by_cases hk : fundamental L r k
  · rw [restricted_apply hk]
    refine ⟨(h hk).1.trans (div_le_div_of_nonneg_right ?_ (by positivity)),
      (add_le_add (h hk).2 hv).trans ?_⟩
    · exact (le_mul_of_one_le_right hC hb).trans
        ((le_add_of_nonneg_right (by positivity)).trans hm)
    rw [← add_div]
    exact div_le_div_of_nonneg_right hm (sq_nonneg _)
  rw [restricted_zero hk, zero_sub, abs_neg, abs_zero, zero_add]
  have hh := height_pos k
  refine ⟨hv.trans ?_, hv.trans (div_le_div_of_nonneg_right
    ((le_add_of_nonneg_left (mul_nonneg hC hb'.le)).trans hm) (sq_nonneg _))⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (omitted_height hr hk) (by positivity)).trans ?_
  unfold M
  linarith only [mul_nonneg (mul_nonneg hC hb'.le) (sq_nonneg (height k))]

theorem comparison_point {C b : ℝ} (hC : 0 ≤ C) (hb : 1 ≤ b) (hr : 0 < r) (ht : 0 < t)
    (hbt : 1 ≤ b * t) (i : Fin N) (f : Frequency → ℝ)
    (h : fundamental L r k → |f k - target r t i k| ≤ C / √L.val ∧
      |f k| ≤ C * b / height k ^ 2) :
    |restricted L r f k ^ 2 - target r t i k ^ 2| ≤
      ((C + 2 * (r:ℝ)^2)*b)^2 / (L.val:ℝ)^(1/8:ℝ) * majorant k := by
  obtain ⟨he,hu⟩ := outside_compare hC hb hr ht hbt i f h
  have hl := width_pos L
  have hp := zero_lt_one.trans_le hb
  refine interpolate (by positivity) (by positivity) ?_ hu
  rw [← Real.rpow_mul_natCast hl.le, show (1/8:ℝ) * ↑(4:ℕ) = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow]
  exact he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
