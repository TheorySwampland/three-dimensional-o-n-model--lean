module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Fan
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Spreading paths which start on a transverse square with side q near a site.
Their first parts are disjoint lines, so the averaged weights are at most
1 / q ^ 2 + 2 / n, and a small box pays for the paths from the site to the
square, continuity/span.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open PhaseDiagram
open scoped Classical

variable {u y : Site} {q n : ℕ} {f w : Site → ℝ} {B M : ℝ}

/-- The starting points of the parallel paths. -/
def lane (u : Site) (i : ℕ × ℕ) : Site := spot u 0 1 0 i.1 i.2

/-- The mean number of visits of the parallel paths. -/
def meshWeight (u : Site) (q n : ℕ) (y : Site) : ℝ :=
  ((q:ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range q ×ˢ Finset.range q, fanWeight (lane u i) 0 1 n y

theorem meshWeight_nonneg (u : Site) (q n : ℕ) (y : Site) : 0 ≤ meshWeight u q n y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => fanWeight_nonneg _ _ _ _ _)

/-- The parallel lines are disjoint. -/
theorem lane_unique {i j : ℕ × ℕ} (hi : y ∈ fanLine (lane u i) 0 1 n)
    (hj : y ∈ fanLine (lane u j) 0 1 n) : i = j := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b, -, hab⟩ := Finset.mem_image.mp hj
  have h1 := congrFun hab (0 + 1)
  have h2 := congrFun hab (0 + 2)
  rw [spot_left, spot_left, lane, lane, spot_left, spot_left] at h1
  rw [spot_right, spot_right, lane, lane, spot_right, spot_right] at h2
  exact Prod.ext (by omega) (by omega)

theorem meshWeight_le (hq : 1 ≤ q) (hn : 1 ≤ n) (u y : Site) :
    meshWeight u q n y ≤ ((q:ℝ) ^ 2)⁻¹ + 2 / n := by
  have hq0 : (0:ℝ) < (q:ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hq) 2
  have h1 : ∑ i ∈ Finset.range q ×ˢ Finset.range q, fanWeight (lane u i) 0 1 n y ≤
      1 + (q:ℝ) ^ 2 * (2 / n) := by
    refine (Finset.sum_le_sum fun i _ => fanWeight_le hn (lane u i) 0 1 y).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_product, Finset.card_range,
      nsmul_eq_mul, Finset.sum_boole]
    refine add_le_add ?_ (le_of_eq (by push_cast; ring))
    have h2 : (Finset.filter (fun i => y ∈ fanLine (lane u i) 0 1 n)
        (Finset.range q ×ˢ Finset.range q)).card ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj =>
        lane_unique (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    exact_mod_cast h2
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hq0.le)).trans_eq ?_
  field_simp

/-- All parallel paths stay in a box. -/
theorem lane_subset {i : ℕ × ℕ} (hi : i ∈ Finset.range q ×ˢ Finset.range q) (m : ℕ) :
    move (lane u i) (box m) ⊆ move u (box (m + q)) := by
  simp only [Finset.mem_product, Finset.mem_range] at hi
  have h1 : lane u i ∈ move u (box q) := spot_mem (.inl rfl) (by simp) (by rw [Nat.abs_cast]; omega)
    (by rw [Nat.abs_cast]; omega)
  intro y hy
  rw [Geometry.mem_move_box] at h1 hy ⊢
  intro k
  have h2 := abs_le.mp (h1 k)
  have h3 := abs_le.mp (hy k)
  rw [abs_le]
  push_cast
  omega

theorem sum_meshWeight (hq : 1 ≤ q) (hn : 1 ≤ n) {A : Finset Site}
    (hA : move u (box (2 * n + q)) ⊆ A) : ∑ y ∈ A, meshWeight u q n y = 4 * n := by
  have hq0 : (q:ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  simp only [meshWeight]
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun i hi =>
    sum_fanWeight_one (.inl rfl) hn ((lane_subset hi _).trans hA), Finset.sum_const,
    Finset.card_product, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- The value at a site is paid by a small box, by small weights and by the averages over the ends. -/
theorem Drops.mesh (h : Drops f w B) (hq : 1 ≤ q) (hn : 1 ≤ n) (u : Site) {A : Finset Site}
    (hA : move u (box (2 * n + q)) ⊆ A) (hM : ∀ i ∈ Finset.range q ×ˢ Finset.range q,
      ∑ y ∈ fanCube (lane u i) 0 1 n, f y ≤ M * (n:ℝ) ^ 3) :
    f u ≤ (2 * q + 4 * n) * B + ∑ x ∈ move u (box q), w x + ∑ y ∈ A, meshWeight u q n y * w y + M := by
  have hq0 : (0:ℝ) < (q:ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hq) 2
  have hn0 : (0:ℝ) < (n:ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) 3
  have h1 (i : ℕ × ℕ) (hi : i ∈ Finset.range q ×ˢ Finset.range q) :
      f u - (2 * q + 4 * n) * B - ∑ x ∈ move u (box q), w x - M ≤
        ∑ y ∈ A, fanWeight (lane u i) 0 1 n y * w y := by
    have hi' := Finset.mem_product.mp hi
    have h2 := h.corner u (Finset.mem_range.mp hi'.1) (Finset.mem_range.mp hi'.2)
    have h3 := h.fan (.inl rfl) hn (lane u i) 0 ((lane_subset hi _).trans hA)
    have h4 := (div_le_iff₀ hn0).mpr (hM i hi)
    change f u ≤ _ + f (lane u i) at h2
    linarith only [h2, h3, h4]
  have h2 := Finset.card_nsmul_le_sum _ _ _ h1
  rw [Finset.card_product, Finset.card_range, nsmul_eq_mul, Finset.sum_comm] at h2
  have h3 : ∑ y ∈ A, meshWeight u q n y * w y = ((q:ℝ) ^ 2)⁻¹ *
      ∑ y ∈ A, ∑ i ∈ Finset.range q ×ˢ Finset.range q, fanWeight (lane u i) 0 1 n y * w y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [meshWeight, mul_assoc, Finset.sum_mul]
  have h4 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hq0.le)
  rw [← h3, ← mul_assoc] at h4
  push_cast at h4
  rw [← sq, inv_mul_cancel₀ hq0.ne', one_mul] at h4
  linarith only [h4]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
