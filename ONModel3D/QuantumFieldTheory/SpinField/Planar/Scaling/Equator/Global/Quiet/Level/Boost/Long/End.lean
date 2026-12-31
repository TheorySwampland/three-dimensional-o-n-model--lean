module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Visible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Once a pivot has passed its observation, a long forward
corridor ends beyond the clipped part of the patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Real Set Biarc Pivot
open scoped RealInnerProductSpace

namespace Site

variable {f : Frame} {l r p w m t x u e : ℝ} {y : Space}
    (h : Site f l r p w m t x u e)
include h

theorem past (hy : ‖y‖ = 1) (hf : t/2 < ⟪f.tangent,y⟫) : t/10 < e*run r y := by
  have he : |e| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,← h.guide.hand,
    f.hh,one_pow]
  have hc : |e*x*(y 2-u*y 1)| ≤ 1 := by
    rw [abs_mul,abs_mul,he,one_mul]
    have hu := mul_le_mul h.guide.low (coord hy 1) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hu
    have hh := (abs_sub _ _).trans (add_le_add (coord hy 2) hu)
    exact (mul_le_mul h.guide.short hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hv := mul_le_mul hc h.height (abs_nonneg _) zero_le_one
  rw [← abs_mul] at hv
  have hi : t/2 < e*((1+u^2)*run x y-x*u*(y 2-u*y 1)) := by
    rw [h.guide.tangent] at hf
    let b := e*((1+u^2)*run x y-x*u*(y 2-u*y 1))
    have hu : t/2 < f.normal 2*f.base 1*b := by unfold b; linarith only [hf]
    have hh := mul_pos (show 0 < f.normal 2 by linarith only [h.guide.up])
      (show 0 < f.base 1 by linarith only [h.guide.seat])
    have hb : 0 < b := pos_of_mul_pos_right ((half_pos h.pos).trans hu) hh.le
    exact hu.trans_le (mul_le_of_le_one_left hb.le ((mul_le_of_le_one_left
      (by linarith only [h.guide.seat] : 0 ≤ f.base 1) h.guide.normal_le).trans h.guide.base_le))
  have hn : t/5 < e*run x y := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn (sq_nonneg u)
    have hm := pow_le_pow_left₀ (abs_nonneg _) h.guide.low 2
    rw [sq_abs] at hm
    linarith only [hn,hh,mul_le_mul_of_nonneg_right hm h.pos.le,hi,
      (abs_le.mp hv).1,h.narrow,h.depth,h.small]
  have hs := mul_le_mul h.shift (coord hy 1) (abs_nonneg _) (by linarith only [h.small])
  rw [← abs_mul] at hs
  have hh : |e*((x-r)*y 1)| ≤ 100*p*1 := by rw [abs_mul,he,one_mul]; exact hs
  unfold run at *
  linarith only [hn,(abs_le.mp hh).1,h.depth,h.small]

theorem finish (hy : ‖y‖ = 1) (hd : ‖y-f.base‖ < 2*t) (hf : t/2 < ⟪f.tangent,y⟫) :
    (patch (clip l r t) r w m).agrees (patch (clip l r t) r w m).floor y := by
  apply off h.rising
  have hi := h.past hy hf
  rcases h.side with hv|hv
  · rw [hv.1] at hi
    exact .inr (by linarith only [hi,h.pos])
  rw [hv.1] at hi
  have hm : r-clip l r t ≤ r-l := sub_le_sub_left (le_max_left _ _) _
  have hh := mul_le_mul_of_nonneg_right hm (show 0 ≤ y 1 by linarith only [h.front hd])
  have hk := mul_le_of_le_one_right (show 0 ≤ r-l by linarith only [h.length,h.small])
    (abs_le.mp (coord hy 1)).2
  left
  unfold run at *
  linarith only [hi,hh,hk,hv.2.2,h.pos]

end Site

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
