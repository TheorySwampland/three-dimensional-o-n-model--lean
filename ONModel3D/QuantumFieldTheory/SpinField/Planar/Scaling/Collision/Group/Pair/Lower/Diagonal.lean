module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair.Upper.Product

/-! Reserve one mark maximizing the first factor. Every other diagonal
term is then bounded by choosing that reserved mark on the first sheet
and the original mark on the second sheet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair

theorem diagonal_le {I : Type} [Fintype I] [DecidableEq I] {a : I → ℕ} (ha : a ≠ 0)
    (A B : I → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) {K : ℝ}
    (hK : ∀ i, 0 < a i → A i * B i ≤ K) :
    ∑ i, (a i : ℝ) * A i * B i ≤
      K + ∑ i, (a i : ℝ) * A i * ∑ j, ((a - Pi.single i 1 : I → ℕ) j : ℝ) * B j := by
  have hs : (Finset.univ.filter fun i => 0 < a i).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hj⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => 0 < a i) A hs
  have hp : 0 < a i := (Finset.mem_filter.mp hi).2
  let row (k : I) := (a k : ℝ) * A k * ∑ j, ((a - Pi.single k 1 : I → ℕ) j : ℝ) * B j
  have hr (k : I) : 0 ≤ row k := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA k))
    (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hB j))
  have hh : row i ≤ ∑ k, row k := Finset.single_le_sum (f := row) (fun k _ => hr k) (Finset.mem_univ i)
  calc
    _ = A i * B i + ∑ j, ((a - Pi.single i 1 : I → ℕ) j : ℝ) * A j * B j :=
      split_count a i hp.ne' A B
    _ ≤ K + (a i : ℝ) * A i * ∑ j, ((a - Pi.single i 1 : I → ℕ) j : ℝ) * B j := by
      refine add_le_add (hK i hp) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases h : a j = 0
      · simp [Pi.sub_apply, h]
      have he : A j ≤ (a i : ℝ) * A i :=
        (hmax j (Finset.mem_filter.mpr ⟨hj, Nat.pos_of_ne_zero h⟩)).trans
          (le_mul_of_one_le_left (hA i) (by exact_mod_cast hp))
      rw [mul_comm _ (A j), mul_assoc]
      exact mul_le_mul_of_nonneg_right he (mul_nonneg (Nat.cast_nonneg _) (hB j))
    _ ≤ K + ∑ k, row k := add_le_add_right hh K

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Pair
