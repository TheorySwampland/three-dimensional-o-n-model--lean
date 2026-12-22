module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Grid.Partition
import Mathlib.Tactic.Linarith

/-! The near-pair term of large-charge/encounter.md (9). A child can
interact with itself and at most 26 other children. Both orientations of
a near pair are counted, so the symmetric degree bound costs exactly 27. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

variable {o x y : Site} {L l : ℕ} {A : Finset Site}

private def neighbors (i : Fin 3 → Fin L) : Finset (Fin 3 → Fin L) :=
  Finset.univ.filter fun j => ∀ a, (i a).val ≤ (j a).val + 1 ∧ (j a).val ≤ (i a).val + 1

private theorem mem_neighbors {i j : Fin 3 → Fin L} :
    j ∈ neighbors i ↔ ∀ a, (i a).val ≤ (j a).val + 1 ∧ (j a).val ≤ (i a).val + 1 := by
  simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_neighbors (i : Fin 3 → Fin L) : (neighbors i).card ≤ 27 := by
  let off (j : Fin 3 → Fin L) : Site := fun a => ((j a).val : ℤ) - (i a).val
  have h : (neighbors i).card ≤ (cube (fun _ => -1) 3).card := by
    refine Finset.card_le_card_of_injOn off ?_ ?_
    · intro j hj
      refine mem_cube.mpr fun a => ?_
      have := mem_neighbors.mp hj a
      unfold off
      omega
    · intro j _ k _ he
      funext a
      apply Fin.ext
      have := congrFun he a
      unfold off at this
      omega
  rw [cube_card] at h
  exact h

private theorem near_neighbors {i j : Fin 3 → Fin L}
    (hx : x ∈ cube (child o l i) l) (hy : y ∈ cube (child o l j) l)
    (hd : dist x y < (l : ℝ)) : j ∈ neighbors i := by
  refine mem_neighbors.mpr fun a => ?_
  have hxy := (dist_le_pi_dist x y a).trans_lt hd
  rw [Int.dist_eq, abs_lt] at hxy
  have he : -(l : ℤ) < x a - y a ∧ x a - y a < l := by exact_mod_cast hxy
  have hi := mem_cube.mp hx a
  have hj := mem_cube.mp hy a
  unfold child at hi hj
  constructor
  · by_contra! h
    have hu := Nat.mul_le_mul_right l (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul, Nat.succ_mul] at hu
    omega
  · by_contra! h
    have hu := Nat.mul_le_mul_right l (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul, Nat.succ_mul] at hu
    omega

private theorem sum_neighbors (f : (Fin 3 → Fin L) → ℝ) :
    ∑ i, ∑ j ∈ neighbors i, f i * f j ≤ 27 * ∑ i, f i ^ 2 := by
  have he : (∑ i, ∑ j ∈ neighbors i, f j ^ 2) = ∑ i, ∑ _ ∈ neighbors i, f i ^ 2 := by
    simp only [neighbors, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [and_comm]
  have hb : (∑ i, ∑ _ ∈ neighbors i, f i ^ 2) ≤ 27 * ∑ i, f i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_neighbors i) (sq_nonneg _)
  have hs : 2 * (∑ i, ∑ j ∈ neighbors i, f i * f j) ≤
      (∑ i, ∑ _ ∈ neighbors i, f i ^ 2) + ∑ i, ∑ j ∈ neighbors i, f j ^ 2 := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    linarith only [sq_nonneg (f i - f j)]
  linarith only [hs, he, hb]

/-- All near pairs in the parent cube, including the diagonal, are
bounded by the sum of square counts on the partition. -/
theorem nearCount_le (hl : 1 ≤ l) (hA : A ⊆ cube o (L * l)) :
    (nearCount A l : ℝ) ≤ 27 * ∑ i : Fin 3 → Fin L, ((A ∩ cube (child o l i) l).card : ℝ)^2 := by
  let D (i : Fin 3 → Fin L) := A ∩ cube (child o l i) l
  let Q (i : Fin 3 → Fin L) := (neighbors i).biUnion fun j => D i ×ˢ D j
  have h : nearCount A l ≤ (Finset.univ.biUnion Q).card := by
    refine Finset.card_le_card ?_
    intro p hp
    obtain ⟨ha,hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp ha
    obtain ⟨i,hi⟩ := exists_child hl (hA hx)
    obtain ⟨j,hj⟩ := exists_child hl (hA hy)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨j, near_neighbors hi hj hd, Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hx, hi⟩, Finset.mem_inter.mpr ⟨hy, hj⟩⟩⟩⟩
  have hn : nearCount A l ≤ ∑ i, ∑ j ∈ neighbors i, (D i).card * (D j).card := by
    refine (h.trans Finset.card_biUnion_le).trans (Finset.sum_le_sum fun i _ => ?_)
    refine Finset.card_biUnion_le.trans ?_
    simp only [Finset.card_product, le_refl]
  have hc : (nearCount A l : ℝ) ≤
      ∑ i, ∑ j ∈ neighbors i, ((D i).card : ℝ) * (D j).card := by exact_mod_cast hn
  exact hc.trans (sum_neighbors fun i => ((D i).card : ℝ))

/-- A set of diameter strictly less than the child side is covered by
at most 27 cells, even if its center is outside the parent. -/
theorem small_cover (hl : 1 ≤ l) (hA : A ⊆ cube o (L*l))
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y < (l : ℝ)) :
    ∃ S : Finset (Fin 3 → Fin L), S.card ≤ 27 ∧
      A ⊆ S.biUnion fun i => cube (child o l i) l := by
  rcases A.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · exact ⟨∅,by simp,by simp [h]⟩
  obtain ⟨i,hi⟩ := exists_child hl (hA hx)
  refine ⟨neighbors i,card_neighbors i,fun y hy => ?_⟩
  obtain ⟨j,hj⟩ := exists_child hl (hA hy)
  exact Finset.mem_biUnion.mpr ⟨j,near_neighbors hi hj (hd _ hx _ hy),hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
end
