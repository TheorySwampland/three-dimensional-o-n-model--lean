module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Definition

/-! Partial sums of the increments recover all observations.
The same prefix recursion gives the phase at each time from angle changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar

open Finset MeasureTheory PhaseDiagram
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {Δ : ℝ} {D : ℂ}

private theorem prefix_step (j : Fin m) :
    univ.filter (fun l : Fin m => l ≤ j) = insert j (univ.filter (fun l => l < j)) := by
  ext l
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  omega

private theorem strict_prefix (j : Fin m) (h : j.val ≠ 0) :
    univ.filter (fun l : Fin m => l < j) =
      univ.filter (fun l => l ≤ (⟨j.val-1, by omega⟩ : Fin m)) := by
  ext l
  simp only [mem_filter, mem_univ, true_and]
  change l.val < j.val ↔ l.val ≤ j.val - 1
  omega

private theorem empty_prefix (j : Fin m) (h : j.val = 0) :
    univ.filter (fun l : Fin m => l < j) = ∅ := by
  ext l
  simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  omega

theorem prev_accum (W : Fin m → ℂ) (j : Fin m) :
    prev (accum W) j = 1 + ∑ l : Fin m with l < j, W l := by
  by_cases h : j.val = 0
  · rw [prev, dite_eq_left h, empty_prefix j h, sum_empty, add_zero]
  · rw [prev, dite_eq_right h, strict_prefix j h]
    rfl

theorem accum_eq (W : Fin m → ℂ) (j : Fin m) : accum W j = prev (accum W) j + W j := by
  rw [prev_accum, accum, prefix_step, sum_insert (by simp)]
  abel

theorem increment_accum (W : Fin m → ℂ) : increment (accum W) = W := by
  funext j
  rw [increment, accum_eq, add_sub_cancel_left]

theorem accum_increment (z : Fin m → ℂ) : accum (increment z) = z := by
  have ht (n : ℕ) (j : Fin m) (hj : j.val = n) : accum (increment z) j = z j := by
    rw [accum_eq, increment]
    suffices h : prev (accum (increment z)) j = prev z j by rw [h]; abel
    induction n generalizing j with
    | zero => simp [prev, hj]
    | succ n ih =>
      have hs : j.val ≠ 0 := by omega
      rw [prev, prev, dite_eq_right hs, dite_eq_right hs, accum_eq, increment]
      rw [ih _ (by simp [hj])]
      abel
  exact funext fun j => ht j.val j rfl

theorem prev_phase (ω : Fin m → Circle) (j : Fin m) :
    prev (phase ω) j = ∏ l : Fin m with l < j, ω l := by
  by_cases h : j.val = 0
  · rw [prev, dite_eq_left h, empty_prefix j h, prod_empty]
  · rw [prev, dite_eq_right h, strict_prefix j h]
    rfl

theorem phase_eq (ω : Fin m → Circle) (j : Fin m) : phase ω j = prev (phase ω) j * ω j := by
  rw [prev_phase, phase, prefix_step, prod_insert (by simp), mul_comm]

theorem prev_points (T : Fin m → ℝ) (ω : Fin m → Circle) (j : Fin m) :
    prev (points T ω) j = (↑(prev T j) : ℂ) * prev (phase ω) j := by
  unfold prev
  split_ifs
  · simp
  · rfl

private theorem full_prefix (h : 0 < m) :
    univ.filter (fun l => l ≤ (⟨m-1, by omega⟩ : Fin m)) = univ := by
  ext i
  simp only [mem_filter, mem_univ, true_and, iff_true]
  change i.val ≤ m - 1
  omega

theorem last_accum (W : Fin m → ℂ) : last (accum W) = 1 + ∑ j, W j := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [last]
  rw [last, dite_eq_left hm, accum, full_prefix hm]

theorem sum_increment (z : Fin m → ℂ) : ∑ i, increment z i = last z - 1 := by
  have h := last_accum (increment z)
  rw [accum_increment] at h
  rw [h, add_sub_cancel_left]

theorem last_phase (ω : Fin m → Circle) : last (phase ω) = ∏ j, ω j := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [last]
  rw [last, dite_eq_left hm, phase, full_prefix hm]

theorem last_points (T : Fin m → ℝ) (ω : Fin m → Circle) :
    last (points T ω) = (↑(last T) : ℂ) * (↑(∏ j, ω j) : ℂ) := by
  rw [← last_phase]
  unfold last
  split_ifs
  · rfl
  · simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar
end
