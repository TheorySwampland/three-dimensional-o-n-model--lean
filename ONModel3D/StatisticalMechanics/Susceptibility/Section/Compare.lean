module

public import ONModel3D.StatisticalMechanics.Susceptibility.Section.Seam
public import ONModel3D.StatisticalMechanics.Susceptibility.Section.Cycle

/-! Two square sections can be compared through a section with side equal
to the product of their sides. The comparison is uniform in field and tilt. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Section

open Stiffness.Slab (Plate)
open FixedCenter.Large.Charge (plane)
open Pressure (sectionLog)

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

theorem normalize {x y r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (h : |x - r^2 * y| ≤ 4 * β * M * r^2) :
    |x / (r*M)^2 - y / M^2| ≤ 4 * β / M := by
  have he : x / (r*M)^2 - y / M^2 = (x - r^2 * y) / (r*M)^2 := by
    field_simp
  rw [he, abs_div, abs_of_nonneg (sq_nonneg (r*M)), div_le_iff₀ (by positivity)]
  exact h.trans_eq (by field_simp)

/-- Compare a multiple of `M` with the independent `M` by `M` blocks. -/
theorem multiple_le (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) (r M : ℕ) [NeZero r] [NeZero M] :
    |sectionLog β hij h t (r*M) - sectionLog β hij h t M| ≤ 4 * β / (M : ℝ) := by
  have hc := abs_log_level_sub_le hβ (fun _ : Plate (r*M) => (plane hij).turn)
    (fun _ => t) (fieldPotential_sub_le (r := r) (M := M) hβ i h)
  rw [log_level_product (chart r M) hβ] at hc
  have hcard : (Fintype.card (Block r) : ℝ) = (r : ℝ)^2 := by simp [Block, sq]
  rw [hcard] at hc
  rw [sectionLog, sectionLog, Nat.cast_mul]
  exact normalize (Nat.cast_pos.mpr (NeZero.pos r)) (Nat.cast_pos.mpr (NeZero.pos M)) hc

theorem compare (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) (M L : ℕ) [NeZero M] [NeZero L] :
    |sectionLog β hij h t M - sectionLog β hij h t L| ≤ 4 * β / (M : ℝ) + 4 * β / (L : ℝ) := by
  refine (abs_sub_le _ (sectionLog β hij h t (L*M)) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact multiple_le hβ hij h t L M
  · have he : sectionLog β hij h t (L*M) = sectionLog β hij h t (M*L) := by
      congr 1
      exact Nat.mul_comm L M
    rw [he]
    exact multiple_le hβ hij h t M L

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Section
