module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Pin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The central window is much thinner than the fixed
quadratic barrier in the shoulder estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric Biarc
open Latitude (widths)
open Bow.Fan (Chart reach power)
open Bow.Contact (constant)

variable {θ d u β w l b r : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}
    {p : ℝ → ℂ} {x : ℂ}

def threshold (w : ℝ) := 1000000*constant*w^2

theorem threshold_pos (hw : 0 < w) : 0 < threshold w := by
  unfold threshold constant
  positivity

namespace Pin

theorem local_dist (h : Pin θ d u β w l g X Y p b) (hr : r ∈ widths)
    (hx : ‖scaled θ r x-scaled θ r (p r)‖ ≤ constant*w) :
    dist x (p r) ≤ 4*constant*w := by
  have hs : constant*w ≤ 1/10 := by unfold constant; linarith only [h.panel.tiny]
  linarith only [near_chart h.panel.scene.base hr (h.unit hr) (hx.trans hs),hx]

theorem error (h : Pin θ d u β w l g X Y p b) (hr : r ∈ widths)
    (hx : dist x (p r) ≤ 4*constant*w) :
    |Fan.score θ d r x b - power (g.center r) (g.radius r) x| ≤ 800*constant*w^2 := by
  have he := Fan.power_compare (h.distance hr) (h.center r hr) (Fan.size θ d r) x
  change |Fan.score θ d r x b - power (g.center r) (g.radius r) x -
    Fan.score θ d r (p r) b| ≤ _ at he
  rw [h.contact r hr,sub_zero] at he
  linarith only [he,mul_le_mul h.panel.fits.lower hx dist_nonneg h.panel.pos.le]

theorem sum_bound (h : Pin θ d u β w l g X Y p b) (hr : r ∈ widths)
    (hx : dist x (p r) ≤ 4*constant*w) :
    g.radius r + dist x (g.center r) ∈ Icc (0:ℝ) 3 := by
  have hi := dist_triangle x (p r) (g.center r)
  rw [h.distance hr] at hi
  unfold constant at hx
  have hr' := (h.sweep.rim r hr).size
  exact ⟨add_nonneg (by linarith only [hr'.1]) dist_nonneg,
    by linarith only [hi,hx,h.panel.tiny,hr'.2]⟩

theorem inner (h : Pin θ d u β w l g X Y p b) (hr : r ∈ widths)
    (hx : dist x (p r) ≤ 4*constant*w)
    (he : threshold w < Fan.score θ d r x b) :
    x ∈ X r ∩ Y r ∩ g.disk r := by
  have hu := h.sum_bound hr hx
  have hp : 0 < constant*w^2 := by have := h.panel.pos; unfold constant; positivity
  have hi : 200000*constant*w^2 < g.radius r - dist x (g.center r) := by
    by_contra! hn
    have ho := mul_le_mul hn hu.2 hu.1 (by linarith only [hp])
    have hd := (abs_le.mp (h.error hr hx)).2
    unfold power at hd
    unfold threshold at he
    linarith only [ho,hd,he,hp]
  refine ⟨?_,mem_ball.mpr (by linarith only [hi,hp])⟩
  by_contra hn
  have hl := (h.sweep.rim r hr).low x hn
  have hj := (h.reach_le x r).trans hx
  linarith only [hl,hi,mul_le_mul h.panel.fits.lower hj (Fan.reach_nonneg ..) h.panel.pos.le]

theorem outer (h : Pin θ d u β w l g X Y p b) (hr : r ∈ widths)
    (hx : dist x (p r) ≤ 4*constant*w)
    (he : Fan.score θ d r x b < -threshold w) :
    x ∉ X r ∪ Y r ∪ g.disk r := by
  have hu := h.sum_bound hr hx
  have hp : 0 < constant*w^2 := by have := h.panel.pos; unfold constant; positivity
  have hi : 200000*constant*w^2 < dist x (g.center r) - g.radius r := by
    by_contra! hn
    have ho := mul_le_mul hn hu.2 hu.1 (by linarith only [hp])
    have hd := (abs_le.mp (h.error hr hx)).1
    unfold power at hd
    unfold threshold at he
    linarith only [ho,hd,he,hp]
  rintro (hn|hn)
  · have hl := (h.sweep.rim r hr).high x hn
    have hj := (h.reach_le x r).trans hx
    linarith only [hl,hi,mul_le_mul h.panel.fits.lower hj (Fan.reach_nonneg ..) h.panel.pos.le]
  have hh : dist x (g.center r) < g.radius r := mem_ball.mp hn
  linarith only [hi,hp,hh]

end Pin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
