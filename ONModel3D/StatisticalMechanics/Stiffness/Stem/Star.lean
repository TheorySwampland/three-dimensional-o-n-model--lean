module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Fan
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Spreading paths from the six neighbours of a site, each away from the site.
Their first parts are disjoint lines, so the averaged weights are at most
1 / 6 + 2 / n, continuity/stem.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open PhaseDiagram
open Directional (adjacent mem_adjacent)
open scoped Classical

variable {x y : Site} {n : ℕ} {f w : Site → ℝ} {B M g : ℝ}

/-- The six directions. -/
def compass : Finset (Fin 3 × ℤ) := Finset.univ ×ˢ {1, -1}

theorem compass_card : compass.card = 6 := by decide

theorem compass_sign {i : Fin 3 × ℤ} (hi : i ∈ compass) : i.2 = 1 ∨ i.2 = -1 := by
  simpa [compass] using hi

/-- The neighbour in a direction. -/
def beside (x : Site) (i : Fin 3 × ℤ) : Site := spot x i.1 i.2 1 0 0

theorem beside_adjacent {i : Fin 3 × ℤ} (hi : i ∈ compass) (x : Site) : beside x i ∈ adjacent x := by
  have h := step_axis (compass_sign hi) x i.1 0 0 0
  rwa [spot_zero, zero_add] at h

/-- The mean number of visits of the paths in all directions. -/
def starWeight (x : Site) (n : ℕ) (y : Site) : ℝ :=
  6⁻¹ * ∑ i ∈ compass, fanWeight (beside x i) i.1 i.2 n y

theorem starWeight_nonneg (x : Site) (n : ℕ) (y : Site) : 0 ≤ starWeight x n y :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => fanWeight_nonneg _ _ _ _ _)

/-- The six lines are disjoint. -/
theorem compass_unique {i j : Fin 3 × ℤ} (hi : i ∈ compass) (hj : j ∈ compass)
    (h : y ∈ fanLine (beside x i) i.1 i.2 n) (h' : y ∈ fanLine (beside x j) j.1 j.2 n) : i = j := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨b, -, hab⟩ := Finset.mem_image.mp h'
  have hs := compass_sign hi
  have hs' := compass_sign hj
  obtain ⟨k, s⟩ := i
  obtain ⟨k', s'⟩ := j
  simp only [beside] at hs hs' hab
  have h1 := congrFun hab k
  rw [(spot_axis (spot x k s 1 0 0) k s a 0 0).trans
    (congrArg (· + s * (a:ℤ)) (spot_axis x k s 1 0 0))] at h1
  have hk : k = k' := by
    rcases axis_cases k' k with h2 | h2 | h2
    · exact h2
    · subst h2
      rw [spot_left, spot_left] at h1
      rcases hs with rfl | rfl <;> omega
    · subst h2
      rw [spot_right, spot_right] at h1
      rcases hs with rfl | rfl <;> omega
  subst hk
  rw [spot_axis, spot_axis] at h1
  refine Prod.ext rfl ?_
  change s = s'
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> omega

theorem starWeight_le (hn : 1 ≤ n) (x y : Site) : starWeight x n y ≤ 1 / 6 + 2 / n := by
  have h1 : ∑ i ∈ compass, fanWeight (beside x i) i.1 i.2 n y ≤ 1 + 6 * (2 / n) := by
    refine (Finset.sum_le_sum fun i _ => fanWeight_le hn (beside x i) i.1 i.2 y).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, compass_card, nsmul_eq_mul, Finset.sum_boole]
    refine add_le_add ?_ (le_of_eq (by norm_num))
    have h2 : (Finset.filter (fun i => y ∈ fanLine (beside x i) i.1 i.2 n) compass).card ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj => compass_unique (Finset.mem_filter.mp hi).1
        (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    exact_mod_cast h2
  rw [starWeight]
  linarith only [h1]

theorem beside_subset {i : Fin 3 × ℤ} (hi : i ∈ compass) (x : Site) (m : ℕ) :
    move (beside x i) (box m) ⊆ move x (box (m + 1)) := by
  have h1 : beside x i ∈ move x (box 1) := spot_mem (compass_sign hi) (by simp) (by simp) (by simp)
  intro y hy
  rw [Geometry.mem_move_box] at h1 hy ⊢
  intro k
  have h2 := abs_le.mp (h1 k)
  have h3 := abs_le.mp (hy k)
  rw [abs_le]
  push_cast at h2 ⊢
  omega

theorem sum_starWeight (hn : 1 ≤ n) {A : Finset Site} (hA : move x (box (2 * n + 1)) ⊆ A) :
    ∑ y ∈ A, starWeight x n y = 4 * n := by
  simp only [starWeight]
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun i hi =>
    sum_fanWeight_one (compass_sign hi) hn ((beside_subset hi x _).trans hA), Finset.sum_const,
    compass_card, nsmul_eq_mul]
  push_cast
  ring

/-- A value which is below the values at all neighbours is paid by small weights and by the
averages over the ends. -/
theorem Drops.star (h : Drops f w B) (hn : 1 ≤ n) (hg : ∀ y ∈ adjacent x, g ≤ B + f y)
    {A : Finset Site} (hA : move x (box (2 * n + 1)) ⊆ A) (hM : ∀ i ∈ compass,
      ∑ y ∈ fanCube (beside x i) i.1 i.2 n, f y ≤ M * (n:ℝ) ^ 3) :
    g ≤ (4 * n + 1) * B + ∑ y ∈ A, starWeight x n y * w y + M := by
  have hn0 : (0:ℝ) < (n:ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) 3
  have h1 (i : Fin 3 × ℤ) (hi : i ∈ compass) : g - (4 * n + 1) * B - M ≤
      ∑ y ∈ A, fanWeight (beside x i) i.1 i.2 n y * w y := by
    have h2 := hg _ (beside_adjacent hi x)
    have h3 := h.fan (compass_sign hi) hn (beside x i) i.1 ((beside_subset hi x _).trans hA)
    have h4 := (div_le_iff₀ hn0).mpr (hM i hi)
    linarith only [h2, h3, h4]
  have h2 := Finset.card_nsmul_le_sum _ _ _ h1
  rw [compass_card, nsmul_eq_mul, Finset.sum_comm] at h2
  have h3 : ∑ y ∈ A, starWeight x n y * w y =
      6⁻¹ * ∑ y ∈ A, ∑ i ∈ compass, fanWeight (beside x i) i.1 i.2 n y * w y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [starWeight, mul_assoc, Finset.sum_mul]
  push_cast at h2
  rw [h3]
  linarith only [h2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
