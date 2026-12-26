module

public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Cone

/-! For each starting site in Q_r every displacement from Q_{2r} to the
outside of Q_r ends inside Q_{3r}. Summing the three squared velocity
differences recovers the Euclidean squared distance. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity

open PhaseDiagram.Decay.Radial (rad square mem_box_iff rad_add_le square_nonneg
  rad_sq_le_square card_box)
open Moment (X)

theorem axis_sum (r : ℕ) :
    (∑ i : Fin 3, pair (box (3*r)) G (gap (affine r i))) =
      ∑ x ∈ box (3*r), ∑ y ∈ box (3*r), G (y-x) * square (y-x) := by
  unfold pair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [square, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gap, affine, affine, add_sub_add_right_eq_sub, Pi.sub_apply,
    Int.cast_sub, sub_sq_comm]

theorem annulus_sum (r : ℕ) :
    (∑ z ∈ box (2*r) \ box r, G z) = (X (2*r) - X r) / 2 := by
  have hs : box r ⊆ box (2*r) := fun _ hz =>
    mem_box_iff.mpr ((mem_box_iff.mp hz).trans (by omega))
  rw [Finset.sum_sdiff_eq_sub hs, G_sum, G_sum, sub_div]

theorem shifted_lower {r : ℕ} {x : Site} (hx : x ∈ box r) :
    (r : ℝ)^2 * (∑ z ∈ box (2*r) \ box r, G z) ≤
      ∑ y ∈ box (3*r), G (y-x) * square (y-x) := by
  let S := box (2*r) \ box r
  have hs : S.image (fun z => z+x) ⊆ box (3*r) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    have h₁ := mem_box_iff.mp (Finset.mem_sdiff.mp hz).1
    have h₂ := mem_box_iff.mp hx
    exact mem_box_iff.mpr ((rad_add_le _ _).trans (by omega))
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => mul_nonneg (G_nonneg _) (square_nonneg _)))
  rw [Finset.sum_image (fun _ _ _ _ he => add_right_cancel he), Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have ht : r < rad z := lt_of_not_ge fun he => (Finset.mem_sdiff.mp hz).2 (mem_box_iff.mpr he)
  rw [add_sub_cancel_right, mul_comm ((r : ℝ)^2)]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ht.le) _).trans
      (rad_sq_le_square z)) (G_nonneg z)

theorem axes_lower (r : ℕ) :
    (r : ℝ)^5 * ((X (2*r) - X r) / 2) ≤
      ∑ i : Fin 3, pair (box (3*r)) G (gap (affine r i)) := by
  have h₁ : (r : ℝ)^3 ≤ (box r).card := by
    rw [card_box]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [Nat.cast_nonneg (α := ℝ) r]) 3
  have h₂ : box r ⊆ box (3*r) := fun _ hz =>
    mem_box_iff.mpr ((mem_box_iff.mp hz).trans (by omega))
  rw [axis_sum, ← annulus_sum, show 5 = 3 + 2 by rfl, pow_add, mul_assoc]
  apply (mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => G_nonneg _))).trans
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg h₂ fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (G_nonneg _) (square_nonneg _))
  exact Finset.sum_le_sum fun _ hx => shifted_lower hx

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity
