module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! A one-sided comparison for the errors in the finite Riccati equation.
After multiplication by the square of the field, its linear term has
the favorable sign for comparison backwards from the right endpoint. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

open Set

variable {x y E t D v z u w B : ℝ} {f g : ℝ → ℝ}

/-- Apply the mean value theorem to the square between an absolute
maximum and the right endpoint. This needs no division at a zero. -/
theorem backward (hxy : x ≤ y) (he : 0 ≤ E)
    (h : ∀ s ∈ Icc x y, ∃ z, HasDerivAt f z s ∧ -(E * |f s|) ≤ f s * z) :
    |f x| ≤ |f y| + 2*E*(y-x) := by
  choose d hd hb using h
  have hc : ContinuousOn f (Icc x y) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy) hc.abs
  refine (hmax (show x ∈ Icc x y from left_mem_Icc.mpr hxy)).trans ?_
  change |f p| ≤ _
  have ha := mul_nonneg (mul_nonneg zero_le_two he) (sub_nonneg.mpr hxy)
  rcases hp.2.eq_or_lt with eq|lt
  · rw [eq]
    exact le_add_of_nonneg_right ha
  by_cases hz : f p = 0
  · rw [hz,abs_zero]
    exact add_nonneg (abs_nonneg _) ha
  have hi : Icc p y ⊆ Icc x y := Icc_subset_Icc hp.1 le_rfl
  obtain ⟨s,hs,hm⟩ := exists_hasDerivAt_eq_slope (fun t => (f t)^2)
    (fun t => 2 * f t * deriv f t) lt ((hc.mono hi).pow 2) fun t ht => by
      have hv := hd t (hi (Ioo_subset_Icc_self ht))
      rw [hv.deriv]
      simpa using! hv.pow 2
  have hs' := hi (Ioo_subset_Icc_self hs)
  rw [(hd s hs').deriv] at hm
  have hm' := (eq_div_iff (sub_pos.mpr lt).ne').mp hm
  have hs₁ : -(E * |f p|) ≤ f s * d s hs' :=
    (neg_le_neg (mul_le_mul_of_nonneg_left (hmax hs') he)).trans (hb s hs')
  have hs₂ := mul_le_mul_of_nonneg_right hs₁ (sub_nonneg.mpr lt.le)
  have hs₃ := mul_le_mul_of_nonneg_left (sub_le_sub_left hp.1 y)
    (mul_nonneg he (abs_nonneg (f p)))
  have hs₄ := mul_le_mul_of_nonneg_left
    (hmax (show y ∈ Icc x y from right_mem_Icc.mpr hxy)) (abs_nonneg (f y))
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hz)
  nlinarith only [hs₂,hs₃,hs₄,hm',sq_abs (f p),sq_abs (f y)]

theorem weighted_slope (hf : HasDerivAt f v t) (hg : HasDerivAt g z t) :
    HasDerivAt (fun x => x^2 * (f x - g x))
      (2*t*(f t-g t)+t^2*(v-z)) t := by
  simpa using! ((hasDerivAt_id' t).pow 2).mul (hf.sub hg)

theorem comparison (ht : 0 < t) (hw : 0 ≤ w) (hu : 1/2 ≤ u)
    (hs : 0 ≤ f t) (hs' : f t ≤ u/t)
    (hf : HasDerivAt f v t) (he : |u*v+(f t)^2| ≤ E) :
    let F := fun t => t^2*(f t - 1/(w+t))
    ∃ z, HasDerivAt F z t ∧
      -((2*t^2*E + |u-1|) * |F t|) ≤ F t * z := by
  have hu' : 0 < u := by linarith
  have hw' := add_pos_of_nonneg_of_pos hw ht
  let g := fun x : ℝ => 1/(w+x)
  have hg : HasDerivAt g (-(g t)^2) t := by
    unfold g
    simpa only [one_div,div_eq_mul_inv,inv_pow,neg_mul,one_mul] using!
      ((hasDerivAt_id' t).const_add w).inv hw'.ne'
  let F := fun x => x^2 * (f x - g x)
  let a := 2/t - f t/u - g t
  let R := t^2/u*(u*v+(f t)^2) + (u-1) * (t*f t/u * (t*g t))
  have ha : 0 ≤ a := by
    have hf₁ : f t/u ≤ 1/t := by rw [div_le_div_iff₀ hu' ht,one_mul]; exact (le_div_iff₀ ht).mp hs'
    have hg₁ : g t ≤ 1/t := one_div_le_one_div_of_le ht (le_add_of_nonneg_left hw)
    unfold a
    rw [show 2/t = 1/t + 1/t by ring]
    linarith only [hf₁,hg₁]
  have hp : 0 ≤ g t := (one_div_pos.mpr hw').le
  have hb : t*f t/u * (t*g t) ≤ 1 := by
    have h₁ : t*f t/u ≤ 1 := (div_le_one hu').mpr ((le_div_iff₀' ht).mp hs')
    have h₂ : t*g t ≤ 1 := by
      unfold g
      rw [← mul_div_assoc, mul_one]
      exact (div_le_one hw').mpr (le_add_of_nonneg_left hw)
    exact (mul_le_of_le_one_left (by positivity) h₁).trans h₂
  have hR : |R| ≤ 2*t^2*E + |u-1| := by
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^2/u)]
      exact mul_le_mul (by rw [div_le_iff₀ hu']; nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg t)])
        he (abs_nonneg _) (by positivity)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ t*f t/u * (t*g t))]
    exact mul_le_of_le_one_right (abs_nonneg _) hb
  refine ⟨a * F t + R, (weighted_slope hf hg).congr_deriv ?_,?_⟩
  · unfold a F R
    field_simp
    ring
  change -(_ * |F t|) ≤ F t * (a * F t + R)
  have h₁ := neg_le_abs (R * F t)
  rw [abs_mul] at h₁
  nlinarith only [h₁,mul_le_mul_of_nonneg_right hR (abs_nonneg (F t)),
    mul_nonneg ha (sq_nonneg (F t))]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
