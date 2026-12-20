module

public import ONModel3D.StatisticalMechanics.LeeYang.Ball
public import ONModel3D.StatisticalMechanics.LeeYang.Cone

/-! Coordinate directions with a common nonnegative site profile,
continuity/cone-source.md, lines 69–83 and 102–103, and
continuity/last-axis.md, lines 22–34. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

variable {I : Type*} {N : ℕ+}

def beam (f : I → ℝ) (j : Fin N) : Axis I N → ℝ
  | none => 0
  | some (i,k) => if k = j then f i else 0

@[simp] theorem beam_none (f : I → ℝ) (j : Fin N) : beam f j none = 0 := rfl

theorem beam_some (f : I → ℝ) (j : Fin N) (i : I) (k : Fin N) :
    beam f j (some (i,k)) = if k = j then f i else 0 := rfl

variable {f : I → ℝ} {a j : Fin N} {t : ℝ}

theorem future_beam (a : Fin N) (hf : ∀ i, 0 < f i) : beam f a ∈ future I a := by
  refine ⟨rfl, fun i => ?_⟩
  have hz : (∑ j ∈ Finset.univ.erase a, beam f a (some (i,j)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp [beam_some, (Finset.mem_erase.mp hj).1]
  rw [hz, beam_some, ite_eq_left rfl]
  exact ⟨hf i, sq_pos_of_pos (hf i)⟩

theorem causal_directions {c : Fin N → ℝ} (hf : ∀ i, 0 ≤ f i) (ha : c a = 0)
    (hc : ∀ j, |c j| ≤ 1) :
    directions (beam f a) (fun j => c j • beam f j) ⊆ causal I a := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨by simp [Finset.sum_apply], fun i => ?_⟩
  have hsum (k : Fin N) :
      (∑ j, w j • c j • beam f j) (some (i,k)) = w k * (c k * f i) := by
    simp [Finset.sum_apply, beam_some, mul_ite]
  rw [Pi.add_apply, beam_some, ite_eq_left rfl, hsum, ha, zero_mul, mul_zero, add_zero]
  refine ⟨hf i, ?_⟩
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase a, (w j)^2 * (f i)^2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Pi.add_apply, beam_some, ite_eq_right (Finset.mem_erase.mp hj).1, zero_add,
        hsum, mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _)
        ((sq_le_one_iff_abs_le_one _).mpr (hc j))) (sq_nonneg _)
    _ ≤ ∑ j, (w j)^2 * (f i)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
    _ ≤ (f i)^2 := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) hw

theorem causal_beam (hf : ∀ i, 0 ≤ f i) (haj : a ≠ j) (ht : |t| ≤ 1) :
    beam f a + t • beam f j ∈ causal I a := by
  let c (k : Fin N) := if k = a then (0 : ℝ) else 1
  have hc (k : Fin N) : |c k| ≤ 1 := by unfold c; split <;> simp
  have h := axis_mem_directions (beam f a) (fun k => c k • beam f k) j (t := t) (abs_le.mp ht)
  simpa only [show c j = 1 from ite_eq_right haj.symm, one_smul] using
    causal_directions hf (show c a = 0 from ite_eq_left rfl) hc h

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
