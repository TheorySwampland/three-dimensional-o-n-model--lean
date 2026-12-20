module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite sign-law perturbations, os/vector/patch.md, lines 43–45.
Two independent copies remove the constant part of the test. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

private theorem cross_le {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 ≤ e)
    (h : Real.log a - Real.log b ≤ e) : a - b ≤ (a + b) * e := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', le_sub_iff_add_le, le_div_iff₀ ha] at hl
  linarith only [hl, mul_le_mul_of_nonneg_right h ha.le, mul_nonneg hb.le he]

variable {α : Type*} [Fintype α] [Nonempty α] {f g u v : α → ℝ} {M C δ : ℝ}

theorem oscillation_same (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hl : ∀ x, |Real.log (f x) - Real.log (g x)| ≤ C * δ)
    (hu : ∀ x y, |u x - u y| ≤ M) :
    |(∑ x, f x * u x) / (∑ x, f x) - (∑ x, g x * u x) / (∑ x, g x)| ≤ 2 * C * M * δ := by
  have he := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hδ
  have hlog (x y) : Real.log (f x * g y) - Real.log (g x * f y) ≤ 2 * C * δ := by
    rw [Real.log_mul (hf x).ne' (hg y).ne', Real.log_mul (hg x).ne' (hf y).ne']
    linarith only [(abs_le.mp (hl x)).2, (abs_le.mp (hl y)).1]
  have hpair (x y) : |(f x * g y - g x * f y) * (u x - u y)| ≤
      (f x * g y + g x * f y) * (2 * C * M * δ) := by
    have ha := mul_pos (hf x) (hg y)
    have hb := mul_pos (hg x) (hf y)
    have hrev : Real.log (g x * f y) - Real.log (f x * g y) ≤ 2 * C * δ := by
      rw [mul_comm (g x), mul_comm (f x)]
      exact hlog y x
    have hd := abs_sub_le_iff.mpr
      ⟨cross_le ha hb he (hlog x y), (cross_le hb ha he hrev).trans_eq (by rw [add_comm])⟩
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_left (hu x y) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hd hM)).trans_eq (by ring)
  have hsum : |∑ x, ∑ y, (f x * g y - g x * f y) * (u x - u y)| ≤
      ∑ x, ∑ y, (f x * g y + g x * f y) * (2 * C * M * δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hpair x y)
  have hid (x y) : (f x * g y - g x * f y) * (u x - u y) =
      (f x * u x) * g y - f x * (g y * u y) + (g x * (f y * u y) - (g x * u x) * f y) := by
    ring
  have hs : (∑ x, ∑ y, (f x * g y - g x * f y) * (u x - u y)) =
      2 * ((∑ x, f x * u x) * (∑ y, g y) - (∑ x, f x) * (∑ y, g y * u y)) := by
    simp only [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Fintype.sum_mul_sum]
    ring
  rw [hs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsum
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, ← Fintype.sum_mul_sum] at hsum
  have hf' := Finset.sum_pos (s := Finset.univ) (fun x _ => hf x) Finset.univ_nonempty
  have hg' := Finset.sum_pos (s := Finset.univ) (fun x _ => hg x) Finset.univ_nonempty
  rw [div_sub_div _ _ hf'.ne' hg'.ne', abs_div, abs_of_pos (mul_pos hf' hg'),
    div_le_iff₀ (mul_pos hf' hg')]
  linarith only [hsum]

theorem oscillation_le (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hl : ∀ x, |Real.log (f x) - Real.log (g x)| ≤ C * δ)
    (hu : ∀ x y, |u x - u y| ≤ M) (hv : ∀ x, |u x - v x| ≤ δ) :
    |(∑ x, f x * u x) / (∑ x, f x) - (∑ x, g x * v x) / (∑ x, g x)| ≤
      (1 + 2 * C * M) * δ := by
  refine (abs_sub_le _ ((∑ x, g x * u x) / (∑ x, g x)) _).trans ?_
  rw [add_mul, one_mul, add_comm δ]
  refine add_le_add (oscillation_same hf hg hM hC hδ hl hu) ?_
  have hg' := Finset.sum_pos (s := Finset.univ) (fun x _ => hg x) Finset.univ_nonempty
  rw [← sub_div, abs_div, abs_of_pos hg', div_le_iff₀ hg', ← Finset.sum_sub_distrib,
    mul_comm δ, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_pos (hg x)]
  exact mul_le_mul_of_nonneg_left (hv x) (hg x).le

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
