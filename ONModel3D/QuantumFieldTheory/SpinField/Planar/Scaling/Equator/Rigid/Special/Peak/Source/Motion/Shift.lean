module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Tube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform chord comparisons when one argument lies in a fixed
compact set. The support of the translated annular window stays a
positive distance from the fixed insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {R δ : ℝ} {q z : Point 2}

def chordFloor (R δ : ℝ) := ((1 + R ^ 2) * ((1 + 2 * R ^ 2) / δ ^ 2 + 2))⁻¹

theorem chordFloor_pos (R : ℝ) (hδ : 0 < δ) : 0 < chordFloor R δ := by
  unfold chordFloor
  positivity

theorem near_chord (hq : ‖q‖ ≤ R) (hz : ‖z‖ ≤ R) :
    dist q z ≤ (1 + R ^ 2) * √(chord q z) := by
  have h₁ := (quadratic_norm q).trans (pow_le_pow_left₀ (norm_nonneg _) hq 2)
  have h₂ := (quadratic_norm z).trans (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  have h₃ := quadratic_nonneg q
  have h₄ := quadratic_nonneg z
  rw [dist_eq_norm]
  apply le_trans (Collision.norm_le_radius _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (chord_mem _ _).1, chord]
  change _ ≤ _ * (radius (q-z)^2 / ((1 + quadratic q) * (1 + quadratic z)))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm ((1+R^2)^2), pow_two (1+R^2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add le_rfl h₁) (add_le_add le_rfl h₂)
    (by positivity) (by positivity)) (sq_nonneg _)

theorem far_chord (hδ : 0 < δ) (hq : ‖q‖ ≤ R) (hz : δ ≤ dist q z) :
    chordFloor R δ ≤ chord q z := by
  let r := dist q z
  have hr : δ ≤ r := hz
  have ha : 0 ≤ R := (norm_nonneg _).trans hq
  have ht : ‖z‖ ≤ R + r := by
    have h := norm_le_norm_add_norm_sub q z
    exact h.trans (add_le_add hq (by rw [← dist_eq_norm]))
  have h₁ := (quadratic_norm q).trans (pow_le_pow_left₀ (norm_nonneg _) hq 2)
  have h₂ : 1 + quadratic z ≤ ((1 + 2 * R^2) / δ^2 + 2) * r^2 := by
    have hs := (quadratic_norm z).trans (pow_le_pow_left₀ (norm_nonneg _) ht 2)
    have hm : 1 + 2 * R^2 ≤ (1 + 2 * R^2) / δ^2 * r^2 := by
      simpa only [div_mul_cancel₀ _ (pow_ne_zero 2 hδ.ne')] using
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hr 2)
          (by positivity : 0 ≤ (1 + 2 * R^2) / δ^2)
    linarith only [hm, hs, sq_nonneg (R-r)]
  have hp : r ≤ radius (q-z) := by unfold r; rw [dist_eq_norm]; exact Collision.norm_le_radius _
  have hu := quadratic_nonneg q
  have hv := quadratic_nonneg z
  change chordFloor _ _ ≤ radius (q-z)^2 / ((1 + quadratic q) * (1 + quadratic z))
  rw [le_div_iff₀ (by positivity), chordFloor, inv_mul_le_iff₀ (by positivity)]
  refine (mul_le_mul (add_le_add le_rfl h₁) h₂ (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hp 2) (by positivity)

theorem shifted_window (n : ℝ) :
    ∃ R ≥ 1, ∃ δ > 0, δ ≤ 1/4 ∧ ∀ a : Point 2, ‖a‖ ≤ δ →
      ∀ q, Cap.window n (q + a) ≠ 0 → δ ≤ ‖q‖ ∧ ‖q‖ ≤ R := by
  obtain ⟨R, hR⟩ := (Cap.window_compact n).isCompact.isBounded.exists_norm_le
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp (Cap.window_center n)
  let δ := min (r/3) (1/4)
  have hd : δ ≤ 1/4 := min_le_right ..
  have hd' : δ ≤ r/3 := min_le_left ..
  refine ⟨max R 0 + 1, le_add_of_nonneg_left (le_max_right ..), δ, by unfold δ; positivity, hd, ?_⟩
  intro a ha q hq
  constructor
  · by_contra! hn
    have hu : ‖q + a‖ < r := (norm_add_le _ _).trans_lt (by linarith only [hn, ha, hd', hr])
    exact hq (he (by rwa [Metric.mem_ball, dist_zero_right]))
  · have hu := hR _ (subset_tsupport _ hq)
    exact (norm_le_norm_add_norm_sub (q+a) q).trans (add_le_add (hu.trans (le_max_left ..))
      (by rw [add_sub_cancel_left]; linarith only [ha, hd]))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
