module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage.Scalar

/-! For a replaced factor one uses the logarithm of its fresh value.
For a retained factor no division is needed, even if that factor vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage

open Finset Four.Stream
open Leaf (Side)
open Five.Angular (Z F)
open Moderate.Exchange (tableGain)

variable {N : ℕ+} {V E : Type} {m : ℕ} {C R s : ℝ} {I : Finset E}

variable {x y z r : ℝ}

theorem replace_factor (hx : 0 ≤ x) (hz : 0 < z) (hy : y = x ∨ y = z)
    (hr : 0 ≤ r) (hu : x ≤ Real.exp r) :
    x * Real.exp (-(r + |Real.log z|)) ≤ y := by
  rcases hy with rfl | rfl
  · exact mul_le_of_le_one_right hx (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg hr (abs_nonneg _))))
  · refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← sub_eq_add_neg, sub_add_cancel_left,
      ← Real.le_log_iff_exp_le hz]
    exact neg_abs_le _

theorem radius_factor (x : ℝ) (hy : 1/2 ≤ y) : x * Real.exp (-(x+1)) ≤ y := by
  have hx : x ≤ Real.exp x := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans (le_trans ?_ hy)
  rw [← Real.exp_add, ← sub_eq_add_neg, sub_add_cancel_left, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1)

variable {A A' r' T T' a b : ℝ}

theorem terminal_factor (ha : 0 < a) (hb : 0 < b)
    (hA : 0 ≤ A) (hA' : A ≤ 1) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hm : A' = A ∨ A' = a) (hn : r' = r ∨ r' = b) (hl : 1/2 ≤ T') :
    (A*r*T) * Real.exp (-(loss r T (Real.log a) (Real.log b))) ≤ A'*r'*T' := by
  have h₁ := replace_factor hA ha hm le_rfl (hA'.trans_eq Real.exp_zero.symm)
  rw [zero_add] at h₁
  have h₂ := replace_factor hr hb hn hr
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp r))
  have h₃ := radius_factor T hl
  have h₄ := mul_le_mul h₁ h₂ (mul_nonneg hr (Real.exp_pos _).le)
    ((mul_nonneg hA (Real.exp_pos _).le).trans h₁)
  refine le_trans (le_of_eq ?_) (mul_le_mul h₄ h₃ (mul_nonneg hT (Real.exp_pos _).le)
    ((mul_nonneg (mul_nonneg hA (Real.exp_pos _).le)
      (mul_nonneg hr (Real.exp_pos _).le)).trans h₄))
  simp only [loss, neg_add, Real.exp_add]
  ring

theorem central_factor (hs : 0 < s) (hr : 0 ≤ r) (hT : 0 ≤ T) (hl : 1/2 ≤ T')
    (a b : ℝ) :
    (T/s) * Real.exp (-(loss r T a b)) ≤ T'/s := by
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hs.le
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hT).trans (radius_factor T hl)
  exact neg_le_neg (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (add_nonneg hr (abs_nonneg _))))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage
end
