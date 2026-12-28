module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Weight

/-!
# Remove one point of the closest pair

At the closest pair the two gaps agree. After one of its points is
removed, the gap of every remaining point grows by at most a factor of
two. The other point of the pair loses its power. This bounds the
weight by weights on one point less.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical.Interaction QFTInfra.Foundation

variable {n : ℕ} {x : Config 2 (n + 1)} {i : Fin (n + 1)} {k l : Fin n}
  {α : Fin (n + 1) → ℝ}

theorem gap_remove (hl : l ≠ k) (hm : gap x i ≤ gap x (i.succAbove l))
    (hk : gap x i = ‖x i - x (i.succAbove k)‖) :
    gap (x ∘ i.succAbove) l ≤ 2 * gap x (i.succAbove l) := by
  obtain ⟨j, hj⟩ := exists_gap x (i.succAbove l)
  have hone := gap_le_one (x ∘ i.succAbove) l
  by_cases hs : j = i.succAbove l
  · rw [hj, separation, ite_eq_left hs]
    linarith
  have hd := gap_le x hs
  rw [hj, separation, ite_eq_right hs, mul_min_of_nonneg _ _ zero_le_two]
  refine le_min (by linarith) ?_
  rcases eq_or_ne j i with rfl | hji
  · have hg := gap_le (x ∘ j.succAbove) hl.symm
    have ht := norm_sub_le_norm_sub_add_norm_sub (x (j.succAbove l)) (x j) (x (j.succAbove k))
    simp only [Function.comp_apply] at hg
    linarith
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
    have hg := gap_le (x ∘ i.succAbove) (i := l) (j := m) fun h => hs (h ▸ rfl)
    simp only [Function.comp_apply] at hg
    linarith [norm_nonneg (x (i.succAbove l) - x (i.succAbove m))]

/-- Remove point i and the power of its partner. -/
def reduce (α : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (k : Fin n) : Fin n → ℝ :=
  Function.update (α ∘ i.succAbove) k 0

theorem reduce_nonneg (hα : ∀ i, 0 ≤ α i) (i : Fin (n + 1)) (k l : Fin n) :
    0 ≤ reduce α i k l := by
  rcases eq_or_ne l k with rfl | h
  · rw [reduce, Function.update_self]
  · rw [reduce, Function.update_of_ne h]
    exact hα _

theorem reduce_le (hα : ∀ i, 0 ≤ α i) (i : Fin (n + 1)) (k l : Fin n) :
    reduce α i k l ≤ α (i.succAbove l) := by
  rcases eq_or_ne l k with rfl | h
  · rw [reduce, Function.update_self]
    exact hα _
  · rw [reduce, Function.update_of_ne h]
    rfl

/-- The contribution when i and its partner are the closest pair. -/
def closest (α : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (k : Fin n) (x : Config 2 (n + 1)) : ℝ :=
  ‖x i - x (i.succAbove k)‖ ^ (-(α i + α (i.succAbove k))) *
    weight (reduce α i k) (x ∘ i.succAbove)

theorem closest_nonneg (α : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (k : Fin n)
    (x : Config 2 (n + 1)) : 0 ≤ closest α i k x :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (weight_nonneg _ _)

theorem weight_le_closest (hα : ∀ i, 0 ≤ α i) (hx : Function.Injective x)
    (hm : ∀ j, gap x i ≤ gap x j) (hk : gap x i = ‖x i - x (i.succAbove k)‖) :
    weight α x ≤ 2 ^ (∑ j, α (i.succAbove j)) * closest α i k x := by
  have hp := gap_pos hx i
  have hn : i.succAbove k ≠ i := Fin.succAbove_ne i k
  have he : gap x (i.succAbove k) = gap x i :=
    le_antisymm ((gap_le x hn.symm).trans_eq ((norm_sub_rev _ _).trans hk.symm)) (hm _)
  have hf (l : Fin n) : gap x (i.succAbove l) ^ (-α (i.succAbove l)) ≤
      (if l = k then gap x i ^ (-α (i.succAbove k)) else 1) *
        (2 ^ α (i.succAbove l) * gap (x ∘ i.succAbove) l ^ (-reduce α i k l)) := by
    rcases eq_or_ne l k with rfl | hl
    · rw [ite_eq_left rfl, he, reduce, Function.update_self, neg_zero, Real.rpow_zero, mul_one]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hp.le _)
        (Real.one_le_rpow one_le_two (hα _))
    · have hg := gap_pos (hx.comp (Fin.succAbove_right_injective (p := i))) l
      have hh : gap (x ∘ i.succAbove) l / 2 ≤ gap x (i.succAbove l) := by
        linarith [gap_remove hl (hm (i.succAbove l)) hk]
      rw [ite_eq_right hl, one_mul, reduce, Function.update_of_ne hl]
      refine (Real.rpow_le_rpow_of_nonpos (half_pos hg) hh
        (neg_nonpos.mpr (hα _))).trans_eq ?_
      rw [Real.div_rpow hg.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
      rfl
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun l _ => Real.rpow_nonneg (gap_nonneg x (i.succAbove l)) _) fun l _ => hf l
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k),
    Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos two_pos] at hprod
  rw [weight, Fin.prod_univ_succAbove _ i, closest, ← hk, neg_add, Real.rpow_add hp]
  refine (mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hp.le _)).trans_eq ?_
  rw [weight]
  ring

/-- Sum over all possible closest pairs. -/
theorem weight_le (hα : ∀ i, 0 ≤ α i) (hx : Function.Injective x) :
    weight α x ≤ 1 + ∑ i, ∑ k, 2 ^ (∑ j, α (i.succAbove j)) * closest α i k x := by
  have hn (i : Fin (n + 1)) (k : Fin n) :
      0 ≤ 2 ^ (∑ j, α (i.succAbove j)) * closest α i k x :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (closest_nonneg α i k x)
  obtain ⟨i, hm⟩ := Finite.exists_min (gap x)
  obtain ⟨j, hj⟩ := exists_gap x i
  by_cases h : gap x i = 1
  · refine le_add_of_le_of_nonneg (Finset.prod_le_one₀
      (fun j _ => Real.rpow_nonneg (gap_nonneg x j) _) fun j _ => ?_)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hn i k)
    rw [le_antisymm (gap_le_one x j) (h.symm.trans_le (hm j)), Real.one_rpow]
  · have hji : j ≠ i := fun he => h (hj.trans (ite_eq_left he))
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    rw [separation, ite_eq_right hji] at hj
    have hk : gap x i = ‖x i - x (i.succAbove k)‖ := by
      rcases min_choice 1 ‖x i - x (i.succAbove k)‖ with he | he
      · exact absurd (hj.trans he) h
      · exact hj.trans he
    refine (weight_le_closest hα hx hm hk).trans (le_add_of_nonneg_of_le zero_le_one ?_)
    exact (Finset.single_le_sum (fun k _ => hn i k) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, 2 ^ (∑ j, α (i.succAbove j)) * closest α i k x)
        (fun i _ => Finset.sum_nonneg fun k _ => hn i k) (Finset.mem_univ i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
