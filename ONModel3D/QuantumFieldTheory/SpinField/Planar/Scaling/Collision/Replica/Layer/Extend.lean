module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Outside

/-! Extend the two endpoint units across sites with zero vertical
coupling. A row at an inactive site can be paid for using the total
mass of the insertions, with no extra factor for the number of layers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose edge)

variable {ν : State} {r : Dose} {a b : Site → ℝ} {U c : ℝ} {i j : Site}

theorem extend_active (hi : r i ≠ 0) : extend ν r a b U i = a i := by
  rw [extend,ite_eq_left hi]

theorem extend_outside (h : Outside ν r a b i) : extend ν r a b U i = growth U * a i := by
  rw [extend,ite_eq_right (not_not.mpr h.1),ite_eq_left h]

theorem growth_one_le (hU : 0 ≤ U) : 1 ≤ growth U :=
  le_add_of_nonneg_right (by positivity)

theorem growth_pos (hU : 0 ≤ U) : 0 < growth U := zero_lt_one.trans_le (growth_one_le hU)

private theorem term_nonneg (hν : IsFreeBoundaryState betaChi ν)
    (hb : ∀ i, 0 < b i) (i j : Site) : 0 ≤ 4 * edge ν i j / b j :=
  div_nonneg (mul_nonneg (by norm_num) (Threshold.twoPoint_nonneg hν _)) (hb j).le

theorem le_extend (hν : IsFreeBoundaryState betaChi ν) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hU : 0 ≤ U) (i : Site) : a i ≤ extend ν r a b U i := by
  rw [extend]
  split
  · exact le_rfl
  refine (le_mul_of_one_le_left (ha i).le (growth_one_le hU)).trans
    (mul_le_mul_of_nonneg_left ?_ (growth_pos hU).le)
  split
  · exact le_rfl
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => term_nonneg hν hb i j)

theorem extend_pos (hν : IsFreeBoundaryState betaChi ν) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hU : 0 ≤ U) (i : Site) : 0 < extend ν r a b U i :=
  (ha i).trans_le (le_extend hν ha hb hU i)

/-- One edge entering the active region is bounded by the extended
unit. The correction sum is needed only when the bare separation fails. -/
theorem extend_edge (hν : IsFreeBoundaryState betaChi ν) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hU : 0 ≤ U) (hi : r i = 0) (hj : r j ≠ 0) :
    4 * growth U * edge ν i j ≤ extend ν r a b U i * b j := by
  rw [extend,ite_eq_right (not_not.mpr hi),mul_comm (4:ℝ) (growth U),mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (growth_pos hU).le
  split
  · rename_i h
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 4)).mp (h.2 j hj)
  · rw [← div_le_iff₀ (hb j)]
    exact (Finset.single_le_sum (fun k _ => term_nonneg hν hb i k)
      (Finsupp.mem_support_iff.mpr hj)).trans (le_add_of_nonneg_left (ha i).le)

/-- Only containment of the test support in the active set is used.
The mass bound is still computed with the original two units. -/
theorem extend_row (hν : IsFreeBoundaryState betaChi ν) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (hU : 0 ≤ U) {q : Dose} (hq : 0 ≤ q)
    (hs : ∀ j, q j ≠ 0 → r j ≠ 0) (ht : ∑ j ∈ q.support, q j * a j * b j ≤ c)
    (hi : r i = 0) :
    (4 * growth U) * (∑ j ∈ q.support, edge ν i j * q j * extend ν r a b U j) ≤
      c * extend ν r a b U i := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (extend_pos hν ha hb hU i).le)
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have h₁ := hs j (Finsupp.mem_support_iff.mp hj)
  rw [extend_active h₁]
  have h₂ := mul_le_mul_of_nonneg_right (extend_edge hν ha hb hU hi h₁)
    (mul_nonneg (hq j) (ha j).le)
  linarith only [h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
