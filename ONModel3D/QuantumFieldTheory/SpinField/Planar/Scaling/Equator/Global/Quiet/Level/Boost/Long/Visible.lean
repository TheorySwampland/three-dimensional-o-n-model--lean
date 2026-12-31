module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Area
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The clipped graph has uniformly small coefficients in both
charts. Its four supporting hemispheres are visible at all points
of the moving edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Set Real Biarc Pivot
open scoped RealInnerProductSpace

variable {f : Frame} {l r p w m t x u e a b : ℝ}

namespace Site

variable (h : Site f l r p w m t x u e)
include h

theorem upright : 3/4 ≤ f.normal 2 := by
  have hi := square f.normal
  rw [h.guide.pole,f.norm_normal] at hi
  have hh : |f.normal 1| ≤ 1/2 := by
    rw [h.guide.right,abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (coord f.norm_normal 2)).trans h.guide.low
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at he
  by_contra! hn
  linarith only [he,hi,pow_le_pow_left₀ (by linarith only [h.guide.up]) hn.le 2]

theorem view (ha : |a| ≤ 1/10^35) (hb : |b| ≤ 1/10^35) (hx : |a*x+b| ≤ t/10^6) :
    Orbit.Turn.View (wall a b) f t := by
  have hw : |u| ≤ 1/10^40 := h.height.trans h.tiny
  have hn := mul_le_mul hb (coord f.norm_normal 1) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hn
  have hi : |(wall a b).score f.base| ≤ t/1000 := by
    have hj : (wall a b).score f.base = (a*x+b-u)*f.base 1 := by
      rw [score,h.guide.back,h.guide.high]
      ring
    rw [hj,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (coord f.norm_base 1)).trans
      ((abs_sub _ _).trans ?_)
    linarith only [hx,h.height,h.narrow,h.depth,h.small]
  refine ⟨⟨h.pos,by linarith only [h.short,h.pos]⟩,?_,?_,?_,hi,rfl⟩
  · rw [Pivot.Support.vertical,wall,dot,Matrix.vec3_dotProduct,triple_zero,triple_one,
      triple_two,h.guide.pole]
    linarith only [h.upright,(abs_le.mp hn).2]
  · have hh : (wall a b).radial f = -(wall a b).score f.base := by
      rw [Pivot.Support.radial,Pivot.Support.score]
      change 0+_ = -(0-_)
      ring
    rw [hh,abs_neg]
    linarith only [hi,h.short]
  have ht : f.tangent 2 = u*f.tangent 1 := by
    have hh := h.guide.normal f.tangent
    rw [f.nt] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left
      (by linarith only [h.guide.up]))
  have h₁ := mul_le_mul ha (coord f.norm_tangent 0) (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hb (coord f.norm_tangent 1) (abs_nonneg _) (by norm_num)
  have h₃ := mul_le_mul hw (coord f.norm_tangent 1) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₁ h₂ h₃
  rw [Pivot.Support.horizontal,wall,dot,Matrix.vec3_dotProduct,triple_zero,triple_one,
    triple_two,ht,abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

theorem area : Orbit.Turn.Area (patch (clip l r t) r w m) f t := by
  have hp : |m| ≤ 1/10^40 := by rw [abs_of_pos h.rising]; exact h.flat
  have hh : |m| ≤ 1/10^35 := hp.trans (by norm_num)
  constructor
  · exact h.view (a := 0) (b := 0) (by norm_num) (by norm_num)
      (by rw [zero_mul,zero_add,abs_zero]; linarith only [h.pos])
  · refine h.view (a := 0) (b := w) (by norm_num) ?_ ?_
    · rw [abs_of_pos h.width]
      linarith only [h.tiny]
    rw [zero_mul,zero_add,abs_of_pos h.width]
    linarith only [h.narrow,h.depth,h.small]
  · refine h.view (a := m) (b := -m*clip l r t) hh ?_ ?_
    · rw [abs_mul,abs_neg]
      exact (mul_le_mul hp h.clipped (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hi : |x-clip l r t| ≤ 101*t := by
      refine (abs_sub_le x r (clip l r t)).trans ?_
      rw [abs_of_nonneg (show 0 ≤ r-clip l r t by linarith only [h.stretch.1,h.small])]
      linarith only [h.shift,h.stretch.2,h.depth,h.small]
    rw [neg_mul,← sub_eq_add_neg,← mul_sub,abs_mul]
    exact (mul_le_mul hp hi (abs_nonneg _) (by norm_num)).trans
      (by linarith only [h.pos])
  refine h.view (a := -m) (b := m*r) (by rwa [abs_neg]) ?_ ?_
  · rw [abs_mul]
    exact (mul_le_mul hp h.last (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [show -m*x+m*r = -(m*(x-r)) by ring,abs_neg,abs_mul]
  exact (mul_le_mul hp h.shift (abs_nonneg _) (by norm_num)).trans
    (by linarith only [h.depth,h.small])

end Site

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
