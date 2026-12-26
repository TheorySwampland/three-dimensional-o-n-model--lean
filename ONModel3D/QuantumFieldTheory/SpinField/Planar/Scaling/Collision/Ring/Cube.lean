module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Definition

/-! A translated lattice cube has the same number of sites for every
center. Rounding the center adds at most one mesh unit to the physical
radius, uniformly over centers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial

variable {r : ℝ}

theorem cube_card_box (n : ℕ) (x : Point 2) (r : ℝ) :
    (cube n x r).card = (box (reach n r)).card := Finset.card_map _

theorem cube_card (n : ℕ) (x : Point 2) (r : ℝ) :
    (cube n x r).card = (2 * reach n r + 1)^3 := by
  rw [cube_card_box, StatisticalMechanics.PhaseDiagram.Pressure.box_card]

theorem cube_card_pos (n : ℕ) (x : Point 2) (r : ℝ) : 0 < (cube n x r).card := by
  rw [cube_card]
  positivity

private theorem volume_eq (n : ℕ) (x : Point 2) (r : ℝ) :
    unit n ^ 3 * (cube n x r).card = (unit n * (2 * (reach n r : ℝ) + 1)) ^ 3 := by
  rw [cube_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one, mul_pow]

theorem cube_card_lower (hr : 0 < r) (n : ℕ) (x : Point 2) :
    r ^ 3 ≤ unit n ^ 3 * (cube n x r).card := by
  rw [volume_eq]
  refine pow_le_pow_left₀ hr.le ((div_le_iff₀' (unit_pos n)).mp ?_) _
  have h : r / unit n < (reach n r : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith only [h, Nat.cast_nonneg (α := ℝ) (reach n r)]

private theorem eventually_small (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, unit n ≤ r :=
  (unit_zero tendsto_id).eventually_le_const hr

theorem cube_card_upper (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Point 2, unit n ^ 3 * (cube n x r).card ≤ 27 * r ^ 3 := by
  filter_upwards [eventually_small hr] with n hn x
  rw [volume_eq, show (27 : ℝ) = 3 ^ 3 by norm_num, ← mul_pow]
  have hu := unit_pos n
  have h : (reach n r : ℝ) ≤ r / unit n := Nat.floor_le (div_nonneg hr.le hu.le)
  refine pow_le_pow_left₀ (by positivity) ?_ _
  linarith only [hn, (le_div_iff₀' hu).mp h]

theorem mem_box_reach_iff (hr : 0 ≤ r) (n : ℕ) (i j : Site) :
    i - j ∈ box (reach n r) ↔ dist (point n i) (point n j) ≤ r := by
  have he : dist (point n i) (point n j) = unit n * ‖i - j‖ := by
    rw [dist_eq_norm, ← point_sub]
    exact Critical.norm_sample_site ⟨_, unit_pos n⟩ _
  have h := div_nonneg hr (unit_pos n).le
  rw [Critical.mem_box_norm, he, ← le_div_iff₀' (unit_pos n),
    pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _), pi_norm_le_iff_of_nonneg h]
  refine forall_congr' fun k => ?_
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Nat.cast_le,
    reach, Nat.le_floor_iff h]

theorem mem_cube_iff (n : ℕ) (x : Point 2) (r : ℝ) (i : Site) :
    i ∈ cube n x r ↔ i - index n x ∈ box (reach n r) := by
  rw [cube, Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    change index n x + j - index n x ∈ box (reach n r)
    rwa [add_sub_cancel_left]
  · intro h
    refine ⟨_, h, ?_⟩
    exact add_sub_cancel _ _

theorem cube_near (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Point 2, ∀ i ∈ cube n x r, dist (point n i) x ≤ 2 * r := by
  filter_upwards [eventually_small hr] with n hn x i hi
  rw [mem_cube_iff, mem_box_reach_iff hr.le] at hi
  have hx : dist (point n (index n x)) x ≤ unit n := rounded_dist ⟨_, unit_pos n⟩ x
  rw [two_mul]
  exact (dist_triangle _ _ _).trans (add_le_add hi (hx.trans hn))

theorem Zone.in_region (D : Zone) (hr : 0 < D.width) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ D.sites n, point n i ∈ D.region := by
  filter_upwards [cube_near hr] with n h i hi
  exact Metric.mem_closedBall.mpr (h D.center i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
