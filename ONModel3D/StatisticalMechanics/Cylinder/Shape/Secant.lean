module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Controlling the value at the left edge from two right-edge values and a uniform second derivative estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Set

variable {a b x y ε : ℝ} {f g j : ℝ → ℝ}

theorem secant (hf : ∀ t ∈ Icc x y, HasDerivAt f (g t) t) (hxy : x < y) :
    ∃ z ∈ Ioo x y, |f y - f x| = |g z| * (y - x) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  refine ⟨z,hz,?_⟩
  rw [he, abs_div, abs_of_pos (sub_pos.mpr hxy), div_mul_cancel₀ _ (sub_pos.mpr hxy).ne']

theorem secant_error (ha : 0 < a) (hab : a < b)
    (hg : ∀ t ∈ Icc a (2*b), HasDerivAt g (j t) t)
    (hj : ∀ t ∈ Icc a (2*b), b^2 * |j t| ≤ ε)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo b (2*b)) :
    b * |g x - g y| ≤ 2 * ε := by
  have hb := ha.trans hab
  have hi := Icc_subset_Icc hx.1.le hy.2.le
  obtain ⟨z,hz,he⟩ := secant (fun t ht => hg t (hi ht)) (hx.2.trans hy.1)
  rw [abs_sub_comm,he]
  calc
    _ ≤ b * (|j z| * (2*b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((sub_le_self y (ha.trans hx.1).le).trans hy.2.le) (abs_nonneg _)) hb.le
    _ = 2 * (b^2 * |j z|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hj z (hi (Ioo_subset_Icc_self hz))) zero_le_two

theorem backward (ha : 0 < a) (hab : a < b)
    (hf : ∀ t ∈ Icc a (2*b), HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc a (2*b), HasDerivAt g (j t) t)
    (hj : ∀ t ∈ Icc a (2*b), b^2 * |j t| ≤ ε) :
    |f a| ≤ 2 * |f b| + |f (2*b)| + 2 * ε := by
  have hb := ha.trans hab
  have hd : b < 2*b := by linarith
  obtain ⟨x,hx,h₁⟩ := secant (fun t ht => hf t (Icc_subset_Icc le_rfl hd.le ht)) hab
  obtain ⟨y,hy,h₂⟩ := secant (fun t ht => hf t (Icc_subset_Icc hab.le le_rfl ht)) hd
  rw [show 2*b - b = b by ring] at h₂
  have h₃ := secant_error ha hab hg hj hx hy
  have hu := mul_le_mul_of_nonneg_left (abs_sub_le (g x) (g y) 0) hb.le
  have hw := abs_sub_le (f a) (f b) 0
  rw [sub_zero, sub_zero] at hu hw
  rw [abs_sub_comm (f a)] at hw
  linarith only [hw,h₁,h₂,h₃,hu,abs_sub (f (2*b)) (f b),mul_nonneg (abs_nonneg (g x)) ha.le]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
