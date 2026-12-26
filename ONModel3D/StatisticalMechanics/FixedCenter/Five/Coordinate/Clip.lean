module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Weight
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Extension to arbitrary noisy observations by clamping to the original interval. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open Set

def clip (b d x : ℝ) : ℝ := phi b d (max 0 (min d x))

variable {b d x y : ℝ}

theorem clip_eq (hx : x ∈ Icc 0 d) : clip b d x = phi b d x := by
  rw [clip, min_eq_right hx.2, max_eq_right hx.1]

theorem continuous_clip (b d : ℝ) : Continuous (clip b d) :=
  (continuous_phi b d).comp (continuous_const.max (continuous_const.min continuous_id))

theorem clip_mem (hd : 0 ≤ d) (x : ℝ) : max 0 (min d x) ∈ Icc 0 d :=
  ⟨le_max_left _ _, max_le hd (min_le_left _ _)⟩

theorem clip_nonneg (hb : 0 < b) (hd : 0 ≤ d) (x : ℝ) : 0 ≤ clip b d x :=
  phi_nonneg hb (clip_mem hd x)

theorem abs_clip_le (hb : 0 < b) (hd : 0 ≤ d) (x : ℝ) : |clip b d x| ≤ 1 := by
  rw [abs_of_nonneg (clip_nonneg hb hd x)]
  exact phi_le_one hb (clip_mem hd x)

theorem abs_phi_sub_le (hb : 0 < b) (hx : x ∈ Icc 0 d) (hy : y ∈ Icc 0 d) :
    |phi b d x - phi b d y| ≤ scale b * |x - y| := by
  have hd (z : ℝ) (_ : z ∈ Icc 0 d) :=
    (hasDerivAt_phi b d z).hasDerivWithinAt (s := Icc 0 d)
  have hu (z : ℝ) (hz : z ∈ Icc 0 d) : ‖phiD b d z‖ ≤ scale b := abs_phiD_le hb hz
  exact (convex_Icc (0 : ℝ) d).norm_image_sub_le_of_norm_hasDerivWithin_le hd hu hy hx

theorem abs_clip_sub_le (hb : 0 < b) (hd : 0 ≤ d) (x y : ℝ) :
    |clip b d x - clip b d y| ≤ scale b * |x - y| := by
  refine (abs_phi_sub_le hb (clip_mem hd x) (clip_mem hd y)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (scale_pos hb).le
  have h : LipschitzWith 1 (fun t : ℝ => max 0 (min d t)) := by
    simpa using (LipschitzWith.const (0 : ℝ)).max ((LipschitzWith.const d).min
      (LipschitzWith.id (α := ℝ)))
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul x y

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
