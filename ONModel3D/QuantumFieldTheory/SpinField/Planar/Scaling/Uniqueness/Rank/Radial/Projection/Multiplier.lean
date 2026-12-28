module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Filter

/-!
# Uniform estimate for removing the selected energy

The continuous cutoffs on the two sides of the energy define a
bounded quotient by the heat residual. At the selected eigenvalue
the numerator also vanishes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter
open scoped Topology InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C W : Submodule ℝ E} {u : I → E}

open Selection.Threshold Selection.Threshold.Transport Module.End

variable {T : E →L[ℝ] E} {D : Set ℝ}

variable {q r L M : ℝ}

def cost (r L M : ℝ) : ℝ :=
  (Real.exp (-L) - Real.exp (-M))⁻¹ + (Real.exp (-r) - Real.exp (-L))⁻¹

theorem cost_pos (hr : r < L) (hm : L < M) : 0 < cost r L M :=
  add_pos (inv_pos.mpr (sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hm))))
    (inv_pos.mpr (sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hr))))

theorem cutoff_nonneg (h : q < r) (t : ℝ) : 0 ≤ cutoff q r t :=
  le_min zero_le_one (div_nonneg (le_max_left _ _)
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h.le))))

theorem cutoff_above (h : L < M) (t : ℝ) :
    1 - cutoff L M t ≤ (Real.exp (-L) - Real.exp (-M))⁻¹ * |t - Real.exp (-L)| := by
  have hp := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg h))
  by_cases ht : Real.exp (-L) ≤ t
  · have he : cutoff L M t = 1 := min_eq_left
      ((one_le_div hp).mpr (le_max_of_le_right (sub_le_sub ht le_rfl)))
    rw [he,sub_self]
    exact mul_nonneg (inv_pos.mpr hp).le (abs_nonneg _)
  have he : (t - Real.exp (-M)) / (Real.exp (-L) - Real.exp (-M)) ≤ cutoff L M t :=
    le_min ((div_le_one hp).mpr (sub_le_sub (le_of_not_ge ht) le_rfl))
      (div_le_div_of_nonneg_right (le_max_right _ _) hp.le)
  refine (sub_le_sub le_rfl he).trans_eq ?_
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ht))]
  field_simp
  ring

theorem cutoff_below (q : ℝ) (hr : r < L) (t : ℝ) :
    cutoff q r t ≤ (Real.exp (-r) - Real.exp (-L))⁻¹ * |t - Real.exp (-L)| := by
  have hp := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hr))
  by_cases hz : cutoff q r t = 0
  · rw [hz]
    exact mul_nonneg (inv_pos.mpr hp).le (abs_nonneg _)
  exact (min_le_left _ _).trans ((le_inv_mul_iff₀ hp).mpr (by
    rw [mul_one]
    exact (sub_le_sub (cutoff_support hz) le_rfl).trans (le_abs_self _)))

def ratio (q r L M t : ℝ) : ℝ :=
  (1 - cutoff L M t + cutoff q r t) / (t - Real.exp (-L))

theorem ratio_bound (hq : q < r) (hr : r < L) (hm : L < M) (t : ℝ) :
    |ratio q r L M t| ≤ cost r L M := by
  by_cases ht : t - Real.exp (-L) = 0
  · simpa only [ratio,ht,div_zero,abs_zero] using (cost_pos hr hm).le
  have h : 0 ≤ 1 - cutoff L M t + cutoff q r t :=
    add_nonneg (sub_nonneg.mpr (min_le_left _ _)) (cutoff_nonneg hq t)
  rw [ratio,abs_div,abs_of_nonneg h,div_le_iff₀ (abs_pos.mpr ht),cost,add_mul]
  exact add_le_add (cutoff_above hm t) (cutoff_below q hr t)

theorem ratio_cancel (q : ℝ) (hr : r < L) (hm : L < M) (t : ℝ) :
    ratio q r L M t * (t - Real.exp (-L)) = 1 - cutoff L M t + cutoff q r t := by
  by_cases ht : t = Real.exp (-L)
  · subst t
    have he : cutoff q r (Real.exp (-L)) = 0 := by
      by_contra h
      exact (Real.exp_lt_exp.mpr (neg_lt_neg hr)).not_ge (cutoff_support h)
    rw [sub_self,mul_zero,cutoff_one hm le_rfl,he,sub_self,add_zero]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
