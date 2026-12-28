module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Cosine
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lebesgue measure in the flattened coordinate is the common
boundary weight. The positive half of the diameter accounts for one
tail, and reflection accounts for the other one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set

def flat (u : ℝ) := (1-u)^2 / (4*u)

theorem flat_reflect {u : ℝ} (hu : u ≠ 0) : flat (-u) = -1 - flat u := by
  unfold flat
  field_simp
  ring

theorem flat_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < flat u :=
  div_pos (sq_pos_of_pos (sub_pos.mpr hu.2)) (mul_pos (by norm_num) hu.1)

theorem flat_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt flat (-(baseWeight u / u^2)) u := by
  have hd := hasDerivAt_id' u
  convert! (((hd.const_sub 1).pow 2).div (hd.const_mul 4) (by positivity)) using 1
  unfold baseWeight
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem flat_inj : InjOn flat (Ioo (0 : ℝ) 1) := by
  intro x hx y hy he
  have hn : 1 - x*y ≠ 0 := by nlinarith only [mul_pos (sub_pos.mpr hx.2) hy.1, hy.2]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x-y) * (1 - x*y) = 0 from ?_)).resolve_right hn
  rw [flat, flat, div_eq_div_iff (mul_ne_zero (by norm_num) hx.1.ne')
    (mul_ne_zero (by norm_num) hy.1.ne')] at he
  linarith only [he]

theorem flat_image : flat '' Ioo (0 : ℝ) 1 = Ioi 0 := by
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact flat_pos hu
  intro y hy
  change 0 < y at hy
  let q := Real.sqrt ((y + 1) / y)
  have he : q ^ 2 = (y + 1) / y := Real.sq_sqrt (by positivity)
  have hq : 1 < q := by
    have h₀ : 0 ≤ q := Real.sqrt_nonneg _
    have h₁ : 1 < (y+1)/y := (one_lt_div hy).mpr (lt_add_of_pos_right _ one_pos)
    nlinarith only [he, h₀, h₁]
  have hp : 0 < q + 1 := by linarith
  refine ⟨(q-1)/(q+1), ⟨div_pos (sub_pos.mpr hq) hp, (div_lt_one hp).mpr (by linarith)⟩, ?_⟩
  have hm : 0 < q-1 := sub_pos.mpr hq
  rw [eq_div_iff hy.ne'] at he
  unfold flat
  field_simp
  linarith only [he]

theorem flat_integral (f : ℝ → ℝ) :
    (∫ y in Ioi (0 : ℝ), f y) =
      ∫ u in Ioo (0 : ℝ) 1, (baseWeight u / u^2) * f (flat u) := by
  rw [← flat_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu => (flat_deriv hu.1).hasDerivWithinAt) flat_inj]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hb : 0 ≤ baseWeight u := div_nonneg
    (sub_nonneg.mpr (pow_le_one₀ hu.1.le hu.2.le)) (by norm_num)
  rw [abs_neg, abs_of_nonneg (div_nonneg hb (sq_nonneg _)), smul_eq_mul]

theorem diameter_sum {f : ℝ → ℝ} (hi : IntegrableOn f (Ioo (-1) 1)) :
    (∫ u in Ioo (-1 : ℝ) 1, f u) = ∫ u in Ioo (0 : ℝ) 1, f u + f (-u) := by
  have hl : IntervalIntegrable f volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mpr
      (hi.mono_set (Ioo_subset_Ioo_right zero_le_one))
  have hr : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (hi.mono_set (Ioo_subset_Ioo_left (by norm_num)))
  have hn : IntervalIntegrable (fun u => f (-u)) volume 0 1 := by
    simpa using (IntervalIntegrable.iff_comp_neg (f := f) (a := 0) (b := -1)
      (by finiteness)).mp hl.symm
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add hr hn, intervalIntegral.integral_comp_neg, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals hl hr]

private theorem reflected_tail (f : ℝ → ℝ) :
    (∫ y in Ioi (0 : ℝ), f (-1 - y)) = ∫ x in Iic (-1 : ℝ), f x := by
  have hi : InjOn (fun y : ℝ => -1 - y) (Ioi 0) := by intro x _ y _ h; linarith
  have he : (fun y : ℝ => -1 - y) '' Ioi 0 = Iio (-1) := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Iio]
    constructor
    · rintro ⟨y, hy, rfl⟩
      linarith
    intro hx
    exact ⟨-1-x, by linarith, sub_sub_cancel _ _⟩
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => -1-y) (-1) x :=
    (hasDerivAt_id' x).const_sub (-1)
  rw [integral_Iic_eq_integral_Iio, ← he, integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun x _ => (hd x).hasDerivWithinAt) hi]
  simp

theorem full_integral {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ x, f x) = (∫ y in Ioi (0 : ℝ), f y + f (-1 - y)) +
      ∫ r in Ioo (0 : ℝ) 1, f (-r) := by
  have hi : Integrable (fun y => f (-1 - y)) :=
    (volume.measurePreserving_sub_left (-1 : ℝ)).integrable_comp_of_integrable hf
  rw [integral_add hf.integrableOn hi.integrableOn, reflected_tail,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_neg, neg_zero,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hf.integrableOn hf.integrableOn]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
