module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Group

/-! Finite graph version of the aggregation over complete tiles.
Only the marked vertices need to be covered. The comparison sum
counts each replacement endpoint exactly once. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark

open NonGaussian Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : Bridge.Graph I E}
    {q : I → ℝ} {C : ℝ} {Y S : Finset I}

theorem group_bound (d : I → Site) (a b : I) (hq : 0 ≤ q) (hC : 0 ≤ C) (hy : Y ⊆ S)
    (h : ∀ y ∈ Y, let D := S.filter fun i => d i = d y
      Trial.markMass g q a {b} D ≤ C * ∑ z ∈ D, response g q a z) :
    Trial.markMass g q a {b} Y ≤ C * ∑ z ∈ S, response g q a z := by
  classical
  let D := S.image d
  have hm (y : I) (h : y ∈ S) : d y ∈ D := Finset.mem_image_of_mem d h
  simp only [Trial.markMass, Finset.sum_singleton] at h ⊢
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => hm i (hy hi)),
    ← Finset.sum_fiberwise_of_maps_to hm (response g q a), Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hx : ∃ y ∈ Y, d y = u
  · obtain ⟨y, hy', rfl⟩ := hx
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (h y hy')
    · exact Finset.filter_subset_filter _ hy
    · exact fun _ _ _ => div_nonneg (pairResponse_nonneg _ hq ..) zero_le_two
  · have he : (Y.filter fun i => d i = u) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun y h =>
        hx ⟨y, (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
    rw [he, Finset.sum_empty]
    exact mul_nonneg hC (Finset.sum_nonneg fun _ _ => response_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark
