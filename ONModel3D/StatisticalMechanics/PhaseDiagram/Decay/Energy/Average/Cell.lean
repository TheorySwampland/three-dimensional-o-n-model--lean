module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Profile
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Comparison of a lattice sum against a smooth window with the integral over
unit cells, summable/laplacian.md. One rounding costs the inverse radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory QFTInfra.Foundation
open Radial (rad square mem_box_iff rad_sq_le_square square_le abs_le_rad)

/-- The corner of the unit cell of a point. -/
def cell (y : Point 2) : Site := fun k => ⌊y k⌋

theorem measurable_cell : Measurable cell :=
  Measurable.of_eval fun k => (measurable_pi_apply k).floor

theorem volume_cell (z : Site) : volume.real (cell ⁻¹' {z}) = 1 := by
  have h : cell ⁻¹' {z} = Set.pi Set.univ fun k => Set.Ico (z k : ℝ) (z k + 1) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Ico, funext_iff, cell, Int.floor_eq_iff]
  rw [h, Measure.real, Real.volume_pi_Ico_toReal fun k => by linarith]
  simp

/-- A finite lattice sum as an integral over cells. -/
theorem integral_cell {F : Site → ℝ} {B : Finset Site} (h : ∀ z ∉ B, F z = 0) :
    ∫ y, F (cell y) = ∑ z ∈ B, F z := by
  have hf : (fun y => F (cell y)) = fun y =>
      ∑ z ∈ B, (cell ⁻¹' {z}).indicator (fun _ => F z) y := by
    funext y
    have h1 (z : Site) : (cell ⁻¹' {z}).indicator (fun _ => F z) y =
        if cell y = z then F z else 0 := by
      split_ifs with hz
      · exact Set.indicator_of_mem hz _
      · exact Set.indicator_of_notMem hz _
    simp only [h1, Finset.sum_ite_eq]
    split_ifs with hy
    · rfl
    · exact h _ hy
  have hm (z : Site) : MeasurableSet (cell ⁻¹' {z}) := measurable_cell (measurableSet_singleton z)
  have hv (z : Site) : volume (cell ⁻¹' {z}) ≠ ⊤ := fun ht => by
    have := volume_cell z
    rw [Measure.real, ht] at this
    norm_num at this
  rw [hf, integral_finsetSum _ fun z _ => (integrable_indicator_iff (hm z)).2
    (integrableOn_const (hv z))]
  exact Finset.sum_congr rfl fun z _ => by
    rw [integral_indicator_const _ (hm z), volume_cell, one_smul]

theorem integrable_ball {f : Point 2 → ℝ} (hf : Measurable f) {M R : ℝ} (hM : ∀ y, |f y| ≤ M)
    (h0 : ∀ y ∉ Metric.closedBall (0 : Point 2) R, f y = 0) : Integrable f := by
  rw [← integrableOn_iff_integrable_of_support_subset
    (s := Metric.closedBall (0 : Point 2) R) fun y hy => by_contra fun h => hy (h0 y h)]
  exact Measure.integrableOn_of_bounded (M := M) measure_closedBall_lt_top.ne
    hf.aestronglyMeasurable (Filter.Eventually.of_forall hM)

theorem abs_integral_ball {f : Point 2 → ℝ} {M R : ℝ} (hR : 0 ≤ R)
    (hM : ∀ y ∈ Metric.closedBall (0 : Point 2) R, |f y| ≤ M)
    (h0 : ∀ y ∉ Metric.closedBall (0 : Point 2) R, f y = 0) : |∫ y, f y| ≤ M * (2*R)^3 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
    fun y hy => (Real.norm_eq_abs _).trans_le (hM y hy)).trans (le_of_eq ?_)
  rw [Measure.real, Real.volume_pi_closedBall _ hR, ENNReal.toReal_ofReal (by positivity)]
  simp

theorem abs_coord_le (y : Point 2) (k : Fin 3) : |y k| ≤ ‖y‖ := norm_le_pi_norm y k

theorem square_cell (y : Point 2) : |∑ k, y k^2 - square (cell y)| ≤ 3 * (2*‖y‖+1) := by
  rw [square, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2*‖y‖+1) fun k _ => ?_).trans (by simp; linarith)
  have h1 := Int.floor_le (y k)
  have h2 := Int.lt_floor_add_one (y k)
  have h3 := abs_le.1 (abs_coord_le y k)
  simp only [cell]
  rw [abs_le]
  constructor <;> nlinarith

theorem norm_le_rad_cell (y : Point 2) : ‖y‖ ≤ rad (cell y) + 1 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have h1 := Int.floor_le (y k)
  have h2 := Int.lt_floor_add_one (y k)
  have h3 := abs_le.1 (abs_le_rad (cell y) k)
  simp only [cell] at h3
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem sq_le_norm (y : Point 2) : ∑ k, y k^2 ≤ 3 * ‖y‖^2 := by
  refine (Finset.sum_le_card_nsmul _ _ (‖y‖^2) fun k _ => ?_).trans (by simp)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le y k) 2

/-- The error of one rounding of the window. -/
theorem bump_cell : ∃ L, 0 ≤ L ∧ ∀ (t : ℝ) (y : Point 2), 1 ≤ t → ‖y‖ ≤ 3*t →
    |bump ((∑ k, y k^2)/t^2) - bump (square (cell y)/t^2)| ≤ L/t := by
  obtain ⟨L,hL,h⟩ := bump_lipschitz
  refine ⟨21*L, by positivity, fun t y ht hy => (h _ _).trans ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  rw [← sub_div, abs_div, abs_of_pos (show 0 < t^2 by positivity), ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) ht0]
  have h1 : |∑ k, y k^2 - square (cell y)| ≤ 21*t := (square_cell y).trans (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ L*t by positivity)]

theorem bump_far {t : ℝ} (ht : 1 ≤ t) {y : Point 2} (hy : 3*t < ‖y‖) :
    bump ((∑ k, y k^2)/t^2) = 0 ∧ bump (square (cell y)/t^2) = 0 := by
  have ht0 : 0 < t := one_pos.trans_le ht
  constructor
  · refine by_contra fun h => ?_
    have h1 := (bump_support h).2
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith [sq_norm_le y]
  · refine by_contra fun h => ?_
    have h1 := (bump_support h).2
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith [rad_sq_le_square (cell y), norm_le_rad_cell y]

theorem rad_cell_lower {t : ℝ} (ht : 4 ≤ t) {y : Point 2}
    (hy : bump ((∑ k, y k^2)/t^2) ≠ 0 ∨ bump (square (cell y)/t^2) ≠ 0) :
    t ≤ 4 * rad (cell y) := by
  have ht0 : 0 < t := by linarith
  have hr : (0:ℝ) ≤ rad (cell y) := Nat.cast_nonneg _
  by_contra! h
  rcases hy with hy | hy
  · have h1 := (bump_support hy).1
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [sq_le_norm y, norm_le_rad_cell y, norm_nonneg y]
  · have h1 := (bump_support hy).1
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [square_le (cell y)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
