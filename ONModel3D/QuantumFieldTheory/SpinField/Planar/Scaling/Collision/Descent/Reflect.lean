module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Definition
import ONModel3D.StatisticalMechanics.LeeYang.Closed

/-! Center the repeated root at zero and reverse all d slots. The
degree of a specialization can drop. Its reflected polynomial then
has additional zeros at the origin and still splits over the reals. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Polynomial
open StatisticalMechanics.LeeYang (splits_iff_complex_roots)

variable {d : ℕ} {P : ℕ → ℝ[X]}

private theorem reflect_splits {p : ℝ[X]} (hs : p.Splits) (hd : p.natDegree ≤ d) :
    (reflect d p).Splits := by
  by_cases hp : p = 0
  · rw [hp,reflect_zero]
    exact Splits.zero
  refine (splits_iff_complex_roots (reflect_eq_zero_iff.not.mpr hp)).mpr fun z hz => ?_
  by_cases h : z = 0
  · rw [h,Complex.zero_im]
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero h)
  have hr : aeval z⁻¹ p = 0 := by
    rw [aeval_def,← eval₂_reflect_eq_zero_iff (algebraMap ℝ ℂ) z⁻¹ d p hd,
      invOf_eq_inv,inv_inv,← aeval_def]
    exact hz
  have hi := (splits_iff_complex_roots hp).mp hs z⁻¹ hr
  rw [← inv_inv z,Complex.inv_im,hi,neg_zero,zero_div]

namespace Pencil

theorem line_degree (h : Pencil d P) (r : ℝ) : (line d P r).natDegree ≤ d := by
  unfold line
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact (natDegree_C_mul_le _ _).trans ((h.degree j hj').trans (Nat.sub_le _ _))

private theorem shift_degree (h : Pencil d P) (r : ℝ) :
    ((line d P r).comp (X - C (d:ℝ))).natDegree ≤ d := by
  rw [natDegree_comp,natDegree_X_sub_C,mul_one]
  exact h.line_degree r

theorem translated_splits (h : Pencil d P) {r : ℝ} (hr : r ≠ 0) :
    (translated d P r).Splits :=
  reflect_splits ((h.splits r hr).comp_X_sub_C _) (h.shift_degree r)

theorem translated_degree (h : Pencil d P) (r : ℝ) : (translated d P r).natDegree ≤ d :=
  natDegree_reflect_le.trans (max_le le_rfl (h.shift_degree r))

theorem translated_zero (h : Pencil d P) (r : ℝ) {k : ℕ} (hk : d < k) :
    (translated d P r).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt ((h.translated_degree r).trans_lt hk)

/-- A term with j long edges cannot contribute before degree j. -/
theorem short_zero (h : Pencil d P) {j k : ℕ} (hj : j ≤ d) (hk : k < j) :
    short d P j k = 0 := by
  unfold short
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_comp,natDegree_X_sub_C,mul_one]
  exact (h.degree j hj).trans_lt (by omega)

theorem translated_coeff (h : Pencil d P) (r : ℝ) {k : ℕ} (hk : k ≤ d) :
    (translated d P r).coeff k = ∑ j ∈ Finset.range (k+1), r^j * short d P j k := by
  rw [translated,coeff_reflect,revAt_le hk,line,Polynomial.sum_comp,finsetSum_coeff]
  simp only [mul_comp,C_comp,coeff_C_mul]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk)) ?_).symm
  intro j hj hj'
  simp only [Finset.mem_range] at hj hj'
  change r^j * short d P j k = 0
  rw [h.short_zero (by omega : j ≤ d) (by omega : k < j),mul_zero]

theorem base_shift (hd : 0 < d) : (base d).comp (X - C (d:ℝ)) = C (d:ℝ)⁻¹ * X := by
  have hne : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [base,add_comp,one_comp,mul_comp,C_comp,X_comp,mul_sub,← C_mul,inv_mul_cancel₀ hne,
    map_one,add_sub_cancel]

theorem shift_initial (h : Pencil d P) :
    (P 0).comp (X - C (d:ℝ)) = C ((P 0).coeff 0 * ((d:ℝ)⁻¹)^d) * X^d := by
  conv_lhs => rw [h.initial]
  rw [mul_comp,C_comp,pow_comp,base_shift h.pos,mul_pow,← mul_assoc,← C_pow,← C_mul]

theorem short_head (h : Pencil d P) : short d P 0 0 ≠ 0 := by
  rw [short,h.shift_initial,coeff_C_mul_X_pow,Nat.sub_zero,ite_eq_left rfl]
  exact mul_ne_zero h.top (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr h.pos.ne')))

theorem short_initial (h : Pencil d P) {k : ℕ} (hk : 0 < k) (hkd : k ≤ d) :
    short d P 0 k = 0 := by
  rw [short,h.shift_initial,coeff_C_mul_X_pow,ite_eq_right (by omega : d-k ≠ d)]

end Pencil
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
