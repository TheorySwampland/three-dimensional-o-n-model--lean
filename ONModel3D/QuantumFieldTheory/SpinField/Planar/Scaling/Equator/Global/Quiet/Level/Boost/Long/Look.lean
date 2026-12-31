module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Guide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Sight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The observation stays ahead of each pivot even at the two
ends of the advancing side. The separation in the tangent plane
is much larger than the height of the raised patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Set Real Metric Biarc Pivot
open scoped RealInnerProductSpace

variable {f : Frame} {x u e c a s r w p m t l b : ℝ} {y : Space} {Y : Set Space}

theorem rightward (f : Frame) (hp : p ∈ Ioc (0:ℝ) (1/10^10))
    (hn : |‖y‖-1| ≤ p/10) (hd : ‖y-f.base‖ ≤ 1000*p)
    (hu : |⟪f.normal,y⟫| ≤ p) (ht : 4*p ≤ ⟪f.tangent,y⟫) :
    3*‖y-f.base‖ < 4*⟪f.tangent,y⟫ := by
  have hi := norm_sub_sq_real y f.base
  rw [f.norm_base,real_inner_comm] at hi
  have hd' : ‖y-f.base‖^2 ≤ p := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hd 2
    linarith only [hh,mul_le_mul_of_nonneg_left hp.2 hp.1.le,hp.1]
  have hh : |‖y‖^2-1| ≤ p := by
    have h₁ : |‖y‖+1| ≤ 3 := abs_le.mpr ⟨by linarith only [norm_nonneg y],
      by linarith only [(abs_le.mp hn).2,hp.2]⟩
    have h₂ := mul_le_mul hn h₁ (abs_nonneg _) (by linarith only [hp.1])
    rw [← abs_mul,show (‖y‖-1)*(‖y‖+1) = ‖y‖^2-1 by ring] at h₂
    linarith only [h₂,hp.1]
  have hb : |⟪f.base,y⟫-1| ≤ p := abs_le.mpr
    ⟨by linarith only [hi,hd',(abs_le.mp hh).1],
      by linarith only [hi,sq_nonneg ‖y-f.base‖,(abs_le.mp hh).2,hp.1]⟩
  have he := f.coordinates (y-f.base)
  rw [real_inner_self_eq_norm_sq,inner_sub_right,inner_sub_right,inner_sub_right,
    f.bb,f.nb,f.tb,sub_zero,sub_zero] at he
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h₁ h₂
  have h₃ := pow_le_pow_left₀ (by linarith only [hp.1] : 0 ≤ 4*p) ht 2
  rw [← sq_lt_sq₀ (by positivity) (by linarith only [hp.1,ht])]
  linarith only [he,h₁,h₂,h₃,pow_pos hp.1 2]

theorem Guide.forward (h : Guide f x u e) (hu : |u| ≤ w)
    (hx : x = r-e*(100*p)) (hp : 0 < p) (hw : w ≤ p/100) (hw₀ : w ≤ 1)
    (hy : y ∈ spot r p w) :
    ‖y-f.base‖ ≤ 1000*p ∧ |⟪f.normal,y⟫| ≤ p ∧ 4*p ≤ ⟪f.tangent,y⟫ := by
  have he : e^2 = 1 := h.hand ▸ f.hh
  have he' : |e| = 1 := by rwa [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow]
  have hw' : 0 ≤ w := (abs_nonneg _).trans hu
  have hn : |y 1| ≤ 2 := (component y 1).trans (by
    linarith only [(abs_lt.mp hy.2.2.2).2,hw₀])
  have hi : |u*y 1| ≤ 2*w := by
    rw [abs_mul,mul_comm 2]
    exact mul_le_mul hu hn (abs_nonneg _) hw'
  have hb : |y 2-u*y 1| ≤ 4*w :=
    (abs_sub _ _).trans (by linarith only [hy.2.2.1,hi])
  have hz := mul_le_mul_of_nonneg_right hy.1.le hp.le
  have hr : |e*run r y| < 2*p := by rw [abs_mul,he',one_mul]; exact hy.2.1
  have hh : e*run x y = e*run r y+100*p*y 1 := by
    rw [hx,run,run]
    linear_combination 100*p*y 1*he
  have ht : 20*p ≤ e*run x y := by linarith only [hh,hz,(abs_lt.mp hr).1,hp]
  have hs : |run x y| ≤ 210*p := by
    rw [← one_mul |run x y|,← he',← abs_mul,abs_of_nonneg (by linarith only [ht,hp])]
    linarith only [hh,(abs_lt.mp hr).2,mul_le_mul_of_nonneg_left (abs_le.mp hn).2 hp.le,hp]
  refine ⟨(h.near (by linarith only [hy.1])).trans ?_,?_,?_⟩
  · linarith only [hs,hb,hy.2.2.2,hw,hp]
  · rw [h.normal,abs_mul,abs_of_pos (by linarith only [h.up] : 0 < f.normal 2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.normal_le).trans
      (by linarith only [hb,hw,hp])
  have hx' : |e*x*u*(y 2-u*y 1)| ≤ 4*w := by
    rw [abs_mul,abs_mul,abs_mul,he',one_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hb
    exact (mul_le_mul h.short h.low (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hm : 16*p ≤ e*((1+u^2)*run x y-x*u*(y 2-u*y 1)) := by
    linarith only [ht,mul_nonneg (sq_nonneg u) (show 0 ≤ e*run x y by
      linarith only [ht,hp]),(abs_le.mp hx').2,hw,hp]
  have hk : 1/4 ≤ f.normal 2*f.base 1 :=
    (show (1:ℝ)/4 ≤ (1/2)*(1/2) by norm_num).trans
      (mul_le_mul h.up h.seat (by norm_num) (by linarith only [h.up]))
  rw [h.tangent]
  linarith only [mul_le_mul hk hm (by positivity) (by linarith only [hk])]

theorem Size.sight (h : Size c a s w p m) (hg : Guide f x u e) (hu : |u| ≤ w)
    (hx : x = r-e*(100*p)) (ht : 10^5*p ≤ t) (hy : Y ⊆ spot r p w) (l b : ℝ) :
    Sight f (patch l b w m).floor (patch l b w m).roof Y t (1000*m) p (4*w) := by
  have hp : p ∈ Ioc (0:ℝ) (1/10^10) :=
    ⟨h.small,by linarith only [h.pitch,h.depth.2]⟩
  have h₁ : w ≤ p/100 := by linarith only [h.narrow,h.small]
  have h₂ : w ≤ 1 := by linarith only [h₁,hp.2]
  have H (y : Space) (hz : y ∈ Y) := hg.forward hu hx hp.1 h₁ h₂ (hy hz)
  have hf (y : Space) (hz : y ∈ Y) : 4*p ≤ ‖y-f.base‖ := by
    have hh := abs_real_inner_le_norm f.tangent (y-f.base)
    rw [inner_sub_right,f.tb,sub_zero,f.norm_tangent,one_mul] at hh
    exact (H y hz).2.2.trans ((le_abs_self _).trans hh)
  refine ⟨mul_pos (by norm_num) h.thickness,by linarith only [h₁,hp.1,ht],
    mul_pos (by norm_num) h.rising,?_,?_,?_,?_,?_,?_⟩
  · intro y hz
    linarith only [(H y hz).1,ht,hp.1]
  · intro y hz
    linarith only [hf y hz,hp.1]
  · intro y hz
    exact rightward f hp (by linarith only [(hy hz).2.2.2,h₁,hp.1])
      (H y hz).1 (H y hz).2.1 (H y hz).2.2
  · intro y hz
    linarith only [mul_le_mul_of_nonneg_left (hf y hz) h.rising.le,h.slope,h.thickness]
  · intro y hz
    rw [floor,abs_neg]
    linarith only [(hy hz).2.2.1,h.thickness]
  intro y hz
  have hb : |y 1| ≤ 2 := (component y 1).trans (by
    linarith only [(abs_lt.mp (hy hz).2.2.2).2,h₂])
  rw [roof]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos h.thickness]
  linarith only [(hy hz).2.2.1,mul_le_mul_of_nonneg_left hb h.thickness.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
