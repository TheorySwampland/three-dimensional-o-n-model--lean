module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Look
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The first chart is based on the raised roof, the second on
the original equator. In each chart the distant left wall can be
brought up to a fixed multiple of the chart radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Set Real Biarc Pivot
open scoped RealInnerProductSpace

def clip (l r t : ℝ) := max l (r-100*t)

structure Site (f : Frame) (l r p w m t x u e : ℝ) : Prop where
  guide : Guide f x u e
  side : e = 1 ∧ u = w ∨ e = -1 ∧ u = 0 ∧ 100*(r-l) ≤ t
  place : x = r-e*(100*p)
  small : 0 < p
  slope : m*p = w
  rising : 0 < m
  flat : m ≤ 1/10^40
  depth : 10^5*p ≤ t
  short : 2*t ≤ 1/10^22
  first : |l| ≤ 1/2
  last : |r| ≤ 1/2
  length : 10^7*p ≤ r-l

variable {f : Frame} {l r p w m t x u e : ℝ} {y : Space}

theorem run_bound (h : Guide f x u e) (y : Space) :
    |run x y| ≤ 2*‖y-f.base‖ := by
  have h₀ := component (y-f.base) 0
  have h₁ := component (y-f.base) 1
  rw [PiLp.sub_apply,h.back] at h₀
  rw [PiLp.sub_apply] at h₁
  have hi := mul_le_mul h.short h₁ (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hi
  unfold run
  exact abs_le.mpr
    ⟨by linarith only [(abs_le.mp h₀).2,(abs_le.mp hi).2,norm_nonneg (y-f.base)],
      by linarith only [(abs_le.mp h₀).1,(abs_le.mp hi).1,norm_nonneg (y-f.base)]⟩

namespace Site

variable (h : Site f l r p w m t x u e)
include h

theorem pos : 0 < t := (mul_pos (by norm_num) h.small).trans_le h.depth
theorem width : 0 < w := (mul_pos h.rising h.small).trans_eq h.slope

theorem narrow : w ≤ p/10^40 := by
  linarith only [mul_le_mul_of_nonneg_right h.flat h.small.le,h.slope]

theorem tiny : w ≤ 1/10^40 := by linarith only [h.narrow,h.depth,h.short]

theorem height : |u| ≤ w := by
  rcases h.side with hh|hh
  · rw [hh.2,abs_of_pos h.width]
  rw [hh.2.1,abs_zero]
  exact h.width.le

theorem shift : |x-r| ≤ 100*p := by
  rw [h.place,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
  have he : |e| = 1 := h.side.elim (fun hs => by rw [hs.1,abs_one])
    (fun hs => by rw [hs.1,abs_neg,abs_one])
  rw [he,one_mul,abs_of_pos (mul_pos (by norm_num) h.small)]

theorem stretch : 10^7*p ≤ r-clip l r t ∧ r-clip l r t ≤ 100*t := by
  unfold clip
  rcases max_choice l (r-100*t) with he|he
  · rw [he]
    exact ⟨h.length,by linarith only [he,le_max_right l (r-100*t)]⟩
  rw [he]
  constructor <;> linarith only [h.depth]

theorem clipped : |clip l r t| ≤ 1/2 := by
  have hh := h.stretch
  exact abs_le.mpr ⟨(abs_le.mp h.first).1.trans (le_max_left _ _),
    by linarith only [hh.1,(abs_le.mp h.last).2,h.small]⟩

theorem front (hy : ‖y-f.base‖ < 2*t) : 1/4 < y 1 := by
  have hi := component (y-f.base) 1
  rw [PiLp.sub_apply] at hi
  linarith only [(abs_le.mp hi).1,h.guide.seat,hy,h.short]

theorem close (hy : ‖y‖ = 1) (hd : ‖y-f.base‖ < 2*t) : |run r y| ≤ 5*t := by
  have hi := mul_le_mul h.shift (coord hy 1) (abs_nonneg _) (by linarith only [h.small])
  rw [← abs_mul] at hi
  have he : run r y = run x y + (x-r)*y 1 := by unfold run; ring
  rw [he]
  exact (abs_add_le _ _).trans
    (by linarith only [run_bound h.guide y,hi,h.depth,hd,h.small])

theorem same (hy : ‖y‖ = 1) (hd : ‖y-f.base‖ < 2*t) :
    (y ∈ (patch (clip l r t) r w m).below ↔ y ∈ (patch l r w m).below) ∧
    (y ∈ (patch (clip l r t) r w m).above ↔ y ∈ (patch l r w m).above) := by
  rcases le_total (r-100*t) l with hh|hh
  · rw [clip,max_eq_left hh]
    exact ⟨Iff.rfl,Iff.rfl⟩
  have hj (b : ℝ) (hb : b ≤ r-100*t) : w*y 1 < m*run b y := by
    rw [← h.slope,mul_assoc]
    apply mul_lt_mul_of_pos_left _ h.rising
    have hx := (abs_le.mp (h.close hy hd)).1
    unfold run at *
    linarith only [hx,mul_le_mul_of_nonneg_right hb (by linarith only [h.front hd] : 0 ≤ y 1),
      mul_lt_mul_of_pos_left (h.front hd) h.pos,
      mul_le_mul_of_nonneg_left (abs_le.mp (coord hy 1)).2 h.small.le,h.depth,h.small]
  rw [clip,max_eq_right hh,mem_below,mem_below,mem_above,mem_above]
  have ha := hj (r-100*t) le_rfl
  have hb := hj _ hh
  constructor
  · exact or_congr Iff.rfl (and_congr_right fun hz =>
      and_congr (iff_of_true (hz.trans ha) (hz.trans hb)) Iff.rfl)
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · rintro (hz|hz|hz)
    · exact .inl hz
    · exact .inl (ha.trans hz)
    exact .inr (.inr hz)
  rintro (hz|hz|hz)
  · exact .inl hz
  · exact .inl (hb.trans hz)
  exact .inr (.inr hz)

end Site
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
