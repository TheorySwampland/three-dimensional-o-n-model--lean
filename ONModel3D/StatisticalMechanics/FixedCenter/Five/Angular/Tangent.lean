module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Law

/-! Convexity of the angular log partition in the logarithms of the squared
radii, with the explicit tangent plane used in centerstep/transfer.md.
An unchanged zero radius contributes zero to the linear term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {w x y : V → ℝ}

theorem Z_mono (h : Network u v J D) (t : E → ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Z u v J t x ≤ Z u v J t y := by
  refine hasSum_le (fun m => ?_) (hasSum_term u v J t hx) (hasSum_term u v J t (hx.trans hxy))
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => pow_nonneg (hx i) _)
    (fun i _ => pow_le_pow_left₀ (hx i) (hxy i) _)) (atom_nonneg h t m)

theorem F_mono (h : Network u v J D) (t : E → ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    F u v J t x ≤ F u v J t y := Real.log_le_log (Z_pos h t x) (Z_mono h t hx hxy)

/-- The log Laplace transform dominates its linearization at the origin.
No division by an individual coordinate is needed. -/
theorem tangent_rescale (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) (r : V → ℝ) :
    F u v J t w + ∑ i, visits u v J t w i * r i ≤ F u v J t (rescale w r) := by
  let L := F u v J t w - F u v J t (rescale w r)
  have hl : Real.exp L * Z u v J t (rescale w r) = Z u v J t w := by
    unfold L F
    rw [Real.exp_sub, Real.exp_log (Z_pos h t w),
      Real.exp_log (Z_pos h t _), div_mul_cancel₀ _ (Z_pos h t _).ne']
  have hz := hasSum_term u v J t hw
  have ht := (hasSum_term u v J t (rescale_nonneg hw r)).mul_left (Real.exp L)
  rw [hl] at ht
  have hs := ((hasSum_load h t w r).add (hz.mul_left L)).add hz
  have he := hasSum_le (hf := hs) (hg := ht) (fun m => by
    rw [term_rescale]
    have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (L + load u v r m))
      (term_nonneg h t hw m)
    rw [Real.exp_add] at hi
    linarith only [hi])
  refine le_of_mul_le_mul_right ?_ (Z_pos h t w)
  unfold L at he
  linarith only [he]

theorem tangent (h : Network u v J D) (t : E → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : ∀ i, y i = 0 → x i = 0) :
    F u v J t x + ∑ i, visits u v J t x i * (Real.log (y i) - Real.log (x i)) ≤ F u v J t y := by
  let r (i) := Real.log (y i) - Real.log (x i)
  refine (tangent_rescale h t hx r).trans (F_mono h t (rescale_nonneg hx r) fun i => ?_)
  rw [rescale]
  by_cases hi : x i = 0
  · rw [hi, zero_mul]
    exact hy i
  have hp : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hi)
  have hq : 0 < y i := lt_of_le_of_ne (hy i) (Ne.symm (mt (hz i) hi))
  unfold r
  rw [Real.exp_sub, Real.exp_log hq, Real.exp_log hp, mul_div_cancel₀ _ hi]

omit [Fintype V] [DecidableEq V] in
theorem rescale_sub (w x y : V → ℝ) : rescale (rescale w x) (y - x) = rescale w y := by
  funext i
  rw [rescale, rescale, rescale, Pi.sub_apply, mul_assoc, ← Real.exp_add, add_sub_cancel]

/-- Convexity also holds on a face, leaving the zero coordinates of the
base table fixed. -/
theorem convex_log (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) :
    ConvexOn ℝ Set.univ (fun r => F u v J t (rescale w r)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  let z := a • x + b • y
  let A := F u v J t (rescale w z)
  let n := visits u v J t (rescale w z)
  have hl (r : V → ℝ) : A + ∑ i, n i * (r - z) i ≤ F u v J t (rescale w r) := by
    have ht := tangent_rescale h t (rescale_nonneg hw z) (r - z)
    rw [rescale_sub] at ht
    exact ht
  have he : a * (A + ∑ i, n i * (x - z) i) + b * (A + ∑ i, n i * (y - z) i) = A := by
    rw [mul_add, mul_add, add_add_add_comm, ← add_mul, hab, one_mul, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine add_eq_left.mpr (sum_eq_zero fun i _ => ?_)
    rw [Pi.sub_apply, Pi.sub_apply]
    have hz : z i = a * x i + b * y i := rfl
    linear_combination -(n i) * hz - n i * z i * hab
  exact he.symm.trans_le (add_le_add (mul_le_mul_of_nonneg_left (hl x) ha)
    (mul_le_mul_of_nonneg_left (hl y) hb))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
