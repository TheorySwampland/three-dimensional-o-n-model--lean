module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! The polygon and shoulder truncate the radial moment at different
distances. Both the large and the half aperture use a bounded shift
from the same polygonal edge scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Set

namespace Power

/-- Logarithm of the common edge scale R/n, where b is π/n. -/
def edge (b t : ℝ) := t + Real.log (b / Real.pi)

/-- Logarithm of the radial cutoff for the actual shoulder. -/
def cutoff (b t : ℝ) := t + Real.log (Real.tan (b / 2))

def distance := |Real.log (1 / 4)| + |Real.log Real.pi|

theorem distance_nonneg : 0 ≤ distance := add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem tangent {b u : ℝ} (hb : b ∈ Ioc 0 1) (hu : u ∈ Icc (b / 2) b) :
    b / 4 ≤ Real.tan (u / 2) ∧ Real.tan (u / 2) ≤ b := by
  have hp := (half_pos hb.1).trans_le hu.1
  have hl := Real.le_tan (half_pos hp).le
    (by linarith only [hu.2, hb.2, Real.two_le_pi])
  have hc : 1 / 2 ≤ Real.cos (u / 2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (half_pos hp).le
      (by linarith only [Real.two_le_pi]) (by linarith only [hu.2, hb.2, Real.two_le_pi])
  refine ⟨by linarith only [hl, hu.1], ?_⟩
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ ((half_pos zero_lt_one).trans_le hc)]
  exact (Real.sin_le (half_pos hp).le).trans
    ((show u / 2 ≤ b * (1 / 2) by linarith only [hu.2]).trans
      (mul_le_mul_of_nonneg_left hc hb.1.le))

theorem cutoff_le {b u : ℝ} (hb : b ∈ Ioc 0 1) (hu : u ∈ Icc (b / 2) b) (t : ℝ) :
    |cutoff u t - edge b t| ≤ distance := by
  obtain ⟨hl, hh⟩ := tangent hb hu
  have ht : 0 < Real.tan (u / 2) := by linarith only [hl, hb.1]
  have hs : 1 / 4 ≤ Real.tan (u / 2) / b := by
    rw [le_div_iff₀ hb.1]
    linarith only [hl]
  have he := Real.log_le_log (by linarith : (0 : ℝ) < 1 / 4) hs
  have hn := Real.log_nonpos (div_pos ht hb.1).le ((div_le_one hb.1).mpr hh)
  rw [cutoff, edge, add_sub_add_left_eq_sub, Real.log_div hb.1.ne' Real.pi_pos.ne',
    sub_sub_eq_add_sub, add_sub_right_comm, ← Real.log_div ht.ne' hb.1.ne']
  exact (abs_add_le _ _).trans (add_le_add
    (by rw [abs_of_nonpos hn]; exact (neg_le_neg he).trans (neg_le_abs _)) le_rfl)

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
