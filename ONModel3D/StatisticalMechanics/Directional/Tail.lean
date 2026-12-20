module

public import ONModel3D.StatisticalMechanics.Directional.Depth
public import ONModel3D.StatisticalMechanics.Directional.Count
public import ONModel3D.StatisticalMechanics.Directional.Geometric

/-! Paths starting on the inner rim and reaching a given site have length
at least its depth minus one, ising-ii/random.md, lines 110–112. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

def rim (B : Finset Site) : Finset Site := B.filter (fun i => ¬ adjacent i ⊆ B)

theorem mem_rim {B : Finset Site} {i : Site} :
    i ∈ rim B ↔ i ∈ B ∧ ¬ adjacent i ⊆ B := Finset.mem_filter

private theorem depth_rim_le {B : Finset Site} {i : Site} (hi : i ∈ rim B) (y : Site) :
    depth B y - 1 ≤ steps i y := by
  obtain ⟨j, hj, hout⟩ := Finset.not_subset.mp (mem_rim.mp hi).2
  have hd := (depth_le y hout).trans (steps_triangle y i j)
  rw [steps_symm y i, steps_adjacent hj] at hd
  omega

theorem count_tail {k : ℝ} (hk : 0 ≤ k) (hk1 : 5*k < 1) (B : Finset Site) (y : Site) :
    (∑ i ∈ rim B, ∑ n ∈ Finset.range B.card, k^n * count y n B i) ≤
      6 * (5*k)^(depth B y - 1) / (1 - 5*k) := by
  rw [Finset.sum_comm, mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (geometric_le (by positivity) hk1 B.card (depth B y - 1)) (by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← Finset.mul_sum]
  by_cases hn : depth B y - 1 ≤ n
  · rw [ite_eq_left hn, mul_pow]
    have hc : (∑ i ∈ rim B, count y n B i) ≤ ∑ i ∈ B, count y n B i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => count_nonneg y n B i)
    exact (mul_le_mul_of_nonneg_left (hc.trans (count_all_le B y n))
      (pow_nonneg hk n)).trans_eq (by rw [mul_comm (k^n), mul_assoc])
  · have hz : ∀ i ∈ rim B, count y n B i = 0 := fun i hi =>
      path_eq_zero ((lt_of_not_ge hn).trans_le (depth_rim_le hi y)) _ _
    rw [ite_eq_right hn, Finset.sum_eq_zero hz, mul_zero, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
