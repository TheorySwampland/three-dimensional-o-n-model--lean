module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Slot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transport observations in a common strip to the two charts
and verify that the first disk fits inside the original frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Real Set Metric
open scoped ComplexConjugate

def left (l : ℝ) := l/100
def right (l : ℝ) := l/50

structure Test (l s : ℝ) (Y : Set ℂ) : Prop where
  scale : Scale l s
  length : ∀ z ∈ Y, |z.re| < l/10^5
  height : ∀ z ∈ Y, |z.im| ≤ 4*thickness s

variable {l s : ℝ} {Y : Set ℂ} {z : ℂ}

theorem left_mem (hl : 0 < l) : left l ∈ Ioc 0 l :=
  ⟨by unfold left; positivity,by unfold left; linarith only [hl]⟩

theorem right_mem (hl : 0 < l) : right l ∈ Ioc 0 l :=
  ⟨by unfold right; positivity,by unfold right; linarith only [hl]⟩

theorem swap_inside (hl : l ∈ Ioc 0 limit) :
    swap (left l) '' ball 0 (radius l) ⊆ ball 0 l := by
  rintro _ ⟨z,hz,rfl⟩
  have ht := length_small hl
  have hn := mem_ball_zero_iff.mp hz
  unfold radius at hn
  have hp := (left_mem hl.1).1
  have he : left l ∈ Ioc (0:ℝ) 1 := ⟨hp,(left_mem hl.1).2.trans ht⟩
  have hx : ‖z‖ ≤ 1 := by linarith only [hn,ht]
  have hm := swap_formula hp (away he hx)
  have h₁ := norm_sub_le ((left l:ℝ):ℂ) (conj z)
  rw [← hm,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,Complex.norm_conj] at h₁
  have hd := norm_sub_norm_le (1:ℂ) (-((left l:ℂ)*conj z/4))
  rw [sub_neg_eq_add,norm_one,norm_neg,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,
    Complex.norm_conj,show ‖(4:ℂ)‖ = 4 by norm_num] at hd
  have hv : 3/4 ≤ ‖1+(left l:ℂ)*conj z/4‖ := by
    linarith only [hd,mul_le_mul he.2 hx (norm_nonneg _) zero_le_one]
  have hw := mul_le_mul_of_nonneg_left hv (norm_nonneg (swap (left l) z))
  rw [mem_ball_zero_iff]
  unfold left at *
  linarith only [h₁,hw,hn,hl.1]

namespace Test

variable (h : Test l s Y)
include h

theorem small (hz : z ∈ Y) : ‖z‖ < l/1000 := by
  linarith only [Complex.norm_le_abs_re_add_abs_im z,h.length z hz,h.height z hz,
    h.scale.narrow,h.scale.length.1]

theorem out : (pole (left l):ℂ) ∉ Y := by
  intro hz
  have hm := left_mem h.scale.length.1
  have hl := length_small h.scale.length
  linarith only [pole_far (show left l ∈ Ioc 0 1 from ⟨hm.1,hm.2.trans hl⟩),h.small hz,hl]

theorem moved (hz : z ∈ swap (left l) '' Y) :
    z.re ∈ Icc (9*l/1000) (11*l/1000) ∧ |z.im| ≤ 16*thickness s := by
  obtain ⟨x,hx,rfl⟩ := hz
  have hm := left_mem h.scale.length.1
  have hl := length_small h.scale.length
  have hs : ‖x‖ ≤ l := by linarith only [h.small hx,h.scale.length.1]
  have ha := swap_position h.scale.length hm hs
  have hb := swap_height ⟨hm.1,hm.2.trans hl⟩ (hs.trans hl)
  unfold left at *
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith only [(abs_le.mp ha).1,(abs_lt.mp (h.length x hx)).2,h.scale.length.1]
  · linarith only [(abs_le.mp ha).2,(abs_lt.mp (h.length x hx)).1,h.scale.length.1]
  linarith only [hb,h.height x hx]

theorem first : Slot l s (swap (left l) '' Y) := by
  refine ⟨h.scale,fun z hz => ⟨?_,?_⟩,fun z hz => ?_⟩
  · linarith only [(h.moved hz).1.1,h.scale.length.1]
  · linarith only [(h.moved hz).1.2,h.scale.length.1]
  linarith only [(h.moved hz).2,thickness_pos s]

theorem next : Slot l s (swap (right l) '' (swap (left l) '' Y)) := by
  suffices ∀ z ∈ swap (left l) '' Y,
      (swap (right l) z).re ∈ Icc (l/200) (l/50) ∧
      |(swap (right l) z).im| ≤ 64*thickness s by
    refine ⟨h.scale,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (this x hx).1
    rintro _ ⟨x,hx,rfl⟩
    exact (this x hx).2
  intro x hx
  obtain ⟨⟨hx₁,hx₂⟩,hy⟩ := h.moved hx
  have hm := right_mem h.scale.length.1
  have hl := length_small h.scale.length
  have hs : ‖x‖ ≤ l := by linarith only [h.first.small hx,h.scale.length.1]
  have ha := swap_position h.scale.length hm hs
  have hb := swap_height ⟨hm.1,hm.2.trans hl⟩ (hs.trans hl)
  unfold right at *
  constructor
  · constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,hx₁,hx₂,h.scale.length.1]
  linarith only [hb,hy]

end Test
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
