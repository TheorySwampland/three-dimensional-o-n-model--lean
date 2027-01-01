module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Guide.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The union of standard caps lies within the inverse chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide

open Set Metric Real Biarc
open Bow.Fan (Chart Wide Sweep radialSize)
open Latitude (widths belt)
open Portal (place)
open scoped Pointwise RealInnerProductSpace

variable {a b C h s r j θ : ℝ} {X Y : ℝ → Set ℂ} {g : Chart}
    {F : ℂ} {Q : Portal.Rigid}

private theorem cap_height {u : ℝ} {z : ℂ} (ha : Pencil.Small a)
    (hu : Pencil.Band u) (hz : z ∈ Pencil.cap a s u) :
    3/10 ≤ turn s (stereo z) 0 := by
  let x := turn s (stereo z)
  have hi : Pencil.slope a u * (Pencil.level a-x 0) < x 2 := hz
  have ht : 3/2 ≤ Pencil.slope a u := by
    rw [Pencil.slope,le_div_iff₀ (show 0 < Pencil.depth a u
      by linarith only [(ha.depth_bounds hu).1])]
    linarith only [(ha.depth_bounds hu).2,hu.sin_range.2,hu.cos_range.1]
  have hx : ‖x‖ = 1 := by unfold x; rw [(turn s).norm_map,stereo_unit]
  have hy := (le_abs_self (x 2)).trans ((component x 2).trans_eq hx)
  change 3/10 ≤ x 0
  by_contra! hn
  linarith only [hi,hy,ha.level_bounds.1,hn,
    mul_le_mul_of_nonneg_right ht
      (show 0 ≤ Pencil.level a-x 0 by linarith only [ha.level_bounds.1,hn])]

theorem wide {z : ℂ} (ha : Pencil.Small a) (hs : s ∈ widths) (hz : z ∈ Pencil.wide a s) :
    ‖turn s (stereo z)-north‖ ≤ 6/5 := by
  have hh : 3/10 ≤ turn s (stereo z) 0 := by
    rcases hz with hl|hr
    · exact cap_height (u := s-Pencil.delta) ha
        ⟨by unfold Pencil.delta; linarith only [hs.1],
          by unfold Pencil.delta; linarith only [hs.2]⟩ hl
    · exact cap_height (u := s+Pencil.delta) ha
        ⟨by unfold Pencil.delta; linarith only [hs.1],
          by unfold Pencil.delta; linarith only [hs.2]⟩ hr
  have hn : ‖north‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq,
      north_inner,north,triple_zero,one_pow]
  have he := chord hn (show ‖turn s (stereo z)‖ = 1 by rw [(turn s).norm_map,stereo_unit])
  rw [north_inner] at he
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]
  linarith only [he,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide
end
