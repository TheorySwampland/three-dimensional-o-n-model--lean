module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Scale
import Mathlib.Tactic

/-! A lower bound on the distance to the pole, uniform in the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open Direction

variable {t b : ℝ}

theorem axis_le_dist (s : Spin N) (i : Axis N) : |s.val i| ≤ dist s (north N) := by
  change _ ≤ dist s.val (north N).val
  rw [dist_eq_norm]
  have h := PiLp.norm_apply_le (s.val - (north N).val) i.val
  simpa [north_apply, i.property.ne', Real.norm_eq_abs] using h

theorem ratio_le_dist {s : Spin N} (hs : 1 / 2 < s.val 0) :
    ‖ratio s‖ ≤ 2 * dist s (north N) := by
  have h₀ : 0 < s.val 0 := by linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [ratio, Real.norm_eq_abs, abs_div, abs_of_pos h₀, div_le_iff₀ h₀]
  nlinarith [axis_le_dist s i, dist_nonneg (x := s) (y := north N)]

theorem Patch.norm_le (h : Patch N t) {a : Field N} (ha : a ∈ Metric.ball 0 t) :
    ‖a‖ ≤ 4 * dist (point 1 a) (north N) := by
  have h₀ := h.lower ha (Metric.mem_ball_self h.pos)
  rw [sub_zero, projected_zero, sub_zero, projected] at h₀
  linarith [ratio_le_dist (h.high a ha)]

theorem Patch.distance (h : Patch N t) {a : Field N} (ha : a ∈ region N L t) :
    ‖a‖ ≤ 4 * Real.sqrt L.val * dist (point L a) (north N) := by
  have h₀ := h.norm_le (scale_mem.mpr ha)
  rw [point_scale, norm_scale, div_le_iff₀ (sqrt_pos L)] at h₀
  linarith

theorem Patch.sq_distance (h : Patch N t) {a : Field N} (ha : a ∈ region N L t) :
    ‖a‖ ^ 2 ≤ 16 * L.val * dist (point L a) (north N) ^ 2 := by
  have hu := pow_le_pow_left₀ (norm_nonneg a) (h.distance ha) 2
  rwa [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), show (4:ℝ)^2 = 16 by norm_num] at hu

theorem Patch.gaussian (h : Patch N t) (hb : 0 < b) {a : Field N} (ha : a ∈ region N L t) :
    Real.exp (-b * L.val * dist (point L a) (north N) ^ 2) ≤
      Real.exp (-(b / 16) * ‖a‖ ^ 2) := by
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (h.sq_distance ha) hb.le]

theorem Patch.weight_le (h : Patch N t) {a : Field N} (ha : a ∈ region N L t) :
    weight (scale L a) ≤ 2 := (h.bound _ (scale_mem.mpr ha)).le

theorem Patch.cap (h : Patch N t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ+, Metric.ball (north N) δ ⊆ point L '' region N L t := by
  obtain ⟨δ, hd, hs⟩ := Metric.mem_nhds_iff.mp h.image_nhds
  exact ⟨δ, hd, fun L => by rw [image_region]; exact hs⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
