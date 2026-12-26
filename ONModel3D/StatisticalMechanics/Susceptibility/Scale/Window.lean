module

public import ONModel3D.StatisticalMechanics.Susceptibility.Scale.Definition
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Slab

/-! Counting the windows of disorder/slice.md (7) in a cube. The
intersection of a time slab with the cube contains O(n (1+R)²) sites.
The quadratic gain for n larger than the radius makes the dyadic sum
bounded by a constant times the volume. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Scale

open Finset
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open Stiffness.Geometry (slab slab_card box_eq_cube)

theorem slab_count (R n : ℕ) (hn : 1 ≤ n) :
    (((box R).filter fun x => (x 2).natAbs ≤ 16 * n).card : ℝ) ≤
      132 * (1 + (R : ℝ)) ^ 2 * n := by
  have he : ((box R).filter fun x => (x 2).natAbs ≤ 16 * n) =
      slab (fun _ => -(R : ℤ)) (2 * R + 1) 2 0 (16 * (n : ℝ)) := by
    rw [box_eq_cube, slab]
    ext x
    rw [mem_filter, mem_filter, sub_zero, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    norm_cast
  rw [he]
  refine (slab_card (by positivity) (by positivity) _).trans ?_
  push_cast
  have h₁ : 2 * (16 * (n : ℝ)) + 1 ≤ 33 * n := by
    linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn]
  have h₂ : 2 * (R : ℝ) + 1 ≤ 2 * (1 + R) := by linarith
  exact (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ 2) (sq_nonneg _) (by positivity)).trans_eq
    (by ring)

theorem weight_sum_le (R n : ℕ) (hn : 1 ≤ n) :
    ∑ x ∈ box R, weight n x ≤
      132 * (1 + (R : ℝ)) ^ 2 * (n * (min 1 ((1 + (R : ℝ)) / n)) ^ 2) := by
  unfold weight
  rw [← sum_filter, ← mul_assoc]
  refine (sum_le_card_nsmul _ _ ((min 1 ((1 + (R : ℝ)) / n)) ^ 2) (fun x hx => ?_)).trans ?_
  · have hr := mem_box_iff.mp (mem_filter.mp hx).1
    exact pow_le_pow_left₀ (by positivity) (min_le_min le_rfl
      (div_le_div_of_nonneg_right (add_le_add_right (Nat.cast_le.mpr hr) _)
        (Nat.cast_nonneg n))) 2
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (slab_count R n hn) (sq_nonneg _)

/-- A telescoping majorant for both sides of the dyadic scale A. -/
theorem weight_step {A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    t * (min 1 (A/t)) ^ 2 ≤ 6 * A ^ 2 / (A + t) - 6 * A ^ 2 / (A + 2 * t) := by
  let u := min 1 (A/t)
  have hu : 0 ≤ u := by unfold u; positivity
  have ha : u * A ≤ A := mul_le_of_le_one_left hA.le (min_le_left _ _)
  have ht' : u * t ≤ A := (le_div_iff₀ ht).mp (min_le_right _ _)
  have h₁ : u * (A + t) ≤ 2 * A := by linarith
  have h₂ : u * (A + 2 * t) ≤ 3 * A := by linarith
  calc
    _ ≤ 6 * A ^ 2 * t / ((A + t) * (A + 2 * t)) := by
      rw [le_div_iff₀ (by positivity)]
      have h := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      change t * u ^ 2 * _ ≤ _
      linarith only [mul_le_mul_of_nonneg_right h ht.le]
    _ = _ := by field_simp; ring

theorem dyadic_sum_le {a b : ℕ} (hab : a ≤ b) {A : ℝ} (hA : 0 < A) :
    ∑ j ∈ Ico a b, (2 : ℝ) ^ j * (min 1 (A / (2 : ℝ) ^ j)) ^ 2 ≤ 6 * A := by
  let F (j : ℕ) := -(6 * A ^ 2 / (A + 2 ^ j))
  calc
    _ ≤ ∑ j ∈ Ico a b, (F (j + 1) - F j) := by
      refine sum_le_sum fun j _ => ?_
      rw [show F (j + 1) - F j = 6 * A ^ 2 / (A + 2 ^ j) - 6 * A ^ 2 / (A + 2 * 2 ^ j)
        by unfold F; rw [pow_succ' (2 : ℝ) j, neg_sub_neg]]
      exact weight_step hA (by positivity)
    _ ≤ 6 * A := by
      rw [sum_Ico_sub F hab]
      unfold F
      rw [neg_sub_neg]
      refine (sub_le_self _ (by positivity)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith [show 0 ≤ A * 2 ^ a by positivity]

theorem cube_weight_le {a b : ℕ} (hab : a ≤ b) (R : ℕ) :
    ∑ x ∈ box R, ∑ j ∈ Ico a b, weight (2 ^ j) x ≤ 792 * (1 + (R : ℝ)) ^ 3 := by
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => weight_sum_le R (2 ^ j)
    (Nat.one_le_iff_ne_zero.mpr (by positivity)))).trans ?_
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left (dyadic_sum_le hab (by positivity : 0 < 1 + (R : ℝ)))
    (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Scale
