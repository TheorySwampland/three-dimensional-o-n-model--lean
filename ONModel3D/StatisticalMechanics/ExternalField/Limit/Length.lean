module

public import ONModel3D.StatisticalMechanics.ExternalField.Limit.Factor

/-! The graph distance, its change along one bond, and the number of
neighbours of a site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit

variable {Λ : Finset Site}

theorem length_nonneg (x : Site) : 0 ≤ length x := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem length_neg (x : Site) : length (-x) = length x := by simp [length]

theorem length_add_le (x y : Site) : length (x + y) ≤ length x + length y := by
  simp only [length, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.add_apply, Int.cast_add]
  exact abs_add_le _ _

theorem length_sub_le (x y : Site) : length x - length y ≤ length (x - y) := by
  have h1 := length_add_le (x - y) y
  rw [sub_add_cancel] at h1
  linarith only [h1]

theorem length_hop (k : Fin 3) : length (hop k) = 1 := by
  rw [length, Finset.sum_eq_single k]
  · simp [hop]
  · intro i _ hi
    simp [hop, Pi.single_eq_of_ne hi]
  · simp

theorem near_of_count {p x : Site} (h : count p x ≠ 0) :
    ∃ k : Fin 3, x = p + hop k ∨ x = p - hop k := by
  by_contra! hn
  apply h
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [ite_eq_right (hn k).1, ite_eq_right (hn k).2, add_zero]

theorem length_of_count {p x : Site} (h : count p x ≠ 0) (y : Site) :
    length (p - y) - 1 ≤ length (x - y) := by
  obtain ⟨k, rfl | rfl⟩ := near_of_count h
  · have h1 := length_add_le (p + hop k - y) (-hop k)
    rw [length_neg, length_hop, show p + hop k - y + -hop k = p - y by abel] at h1
    linarith only [h1]
  · have h1 := length_add_le (p - hop k - y) (hop k)
    rw [length_hop, show p - hop k - y + hop k = p - y by abel] at h1
    linarith only [h1]

theorem sum_count_le (p : Site) (Λ : Finset Site) : ∑ x : ↥Λ, count p x.val ≤ 6 := by
  rw [Finset.sum_coe_sort Λ (count p)]
  unfold count
  rw [Finset.sum_comm]
  have h1 (q : Site) : ∑ x ∈ Λ, (if x = q then (1:ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']
    split <;> norm_num
  refine (Finset.sum_le_sum fun k _ => Finset.sum_add_distrib.trans_le
    (add_le_add (h1 (p + hop k)) (h1 (p - hop k)))).trans_eq ?_
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit
end
