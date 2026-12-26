module

public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Numerator

/-! Rescale the source to keep the logarithmic cost at most one half.
The response of the rescaled source recovers the original zero-field form
after multiplication by one plus the zero-field quadratic mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray

variable {V E : Type} [Fintype V] [Fintype E]

theorem total_scale (K : V → V → ℝ) (w : V → ℝ) (a : ℝ) :
    total K (fun x => a * w x) = a ^ 2 * total K w := by
  simp only [total, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem form_scale (K : V → V → ℝ) (w f : V → ℝ) (a : ℝ) :
    form K (fun x => a * w x) f = a ^ 2 * form K w f := by
  simp only [form, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem exists_small {K : V → V → ℝ} {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hm : 0 ≤ total K w) :
    ∃ q : V → ℝ, (∀ x, 0 ≤ q x) ∧ (∀ x, q x ≤ w x) ∧ total K q ≤ 1 ∧
      ∀ f, form K w f = (1 + total K w) * form K q f := by
  let a := (Real.sqrt (1 + total K w))⁻¹
  have hs : 1 ≤ Real.sqrt (1 + total K w) := Real.one_le_sqrt.mpr (by linarith)
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ hs
  have hp : 0 < 1 + total K w := by linarith
  have h2 : a ^ 2 = (1 + total K w)⁻¹ := by
    unfold a
    rw [inv_pow, Real.sq_sqrt hp.le]
  refine ⟨fun x => a * w x, fun x => mul_nonneg ha (hw x),
    fun x => mul_le_of_le_one_left (hw x) ha', ?_, ?_⟩
  · rw [total_scale, h2, inv_mul_le_iff₀ hp, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  · intro f
    rw [form_scale, h2, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

variable (u v : E → V) {J : E → ℝ} {w : V → ℝ}

theorem form_small (hJ : ∀ e, 0 ≤ J e) (hw : ∀ x, 0 ≤ w x)
    (hm : total (T u v J 0) w ≤ 1) (f : V → ℝ) :
    form (T u v J 0) w f ≤ Real.exp (1 / 2) * form (T u v J w) w f := by
  have he : Real.exp (total (T u v J 0) w / 2) ≤ Real.exp (1 / 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hm zero_le_two)
  simp only [form, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h := (T_le u v hJ hw x y).trans
    (mul_le_mul_of_nonneg_right he (T_nonneg u v hJ w x y))
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (mul_nonneg (hw x) (hw y))) (sq_nonneg (f x - f y))) ?_
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray
end
