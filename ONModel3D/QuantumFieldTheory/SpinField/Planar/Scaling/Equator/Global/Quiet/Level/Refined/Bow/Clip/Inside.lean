module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Comparison
import Mathlib.Tactic.Linarith

/-! Every possible intermediate cut remains inside the original
table. This estimate uses the upper power bound of the reference
disk and does not depend on the labels of the changing cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Set Metric Real
open Latitude (widths)
open Bow.Fan (Chart reach)
open Loop.Ratio (radius)

variable {C θ β w l r : ℝ} {g : Chart} {X Y S V : ℝ → Set ℂ} {x : ℂ}

namespace Setup

theorem close (e : Setup C θ β w l g X Y) (hr : r ∈ widths)
    (hx : x ∈ X r ∪ Y r ∪ g.disk r) : ‖x‖ < 1 := by
  have h := e.sweep.rim r hr
  have hs := e.radius r hr
  have ht := dist_triangle x (g.center r) 0
  rw [dist_zero_right,dist_zero_right] at ht
  rcases hx with hx|hx
  · have hb : ‖x‖ < 2 := mem_ball_zero_iff.mp
      ((union_subset (e.sweep.left.bounded r hr) (e.sweep.right.bounded r hr)) hx)
    have he := dist_triangle x 0 (g.start r)
    rw [dist_zero_right,dist_zero_left] at he
    have hu : reach (g.start r) (g.finish r) x ≤ 3 :=
      (min_le_left ..).trans (by linarith only [he,hb,(e.ends hr).1])
    have hw := mul_le_mul (e.active.2.trans e.tiny.2) hu (Fan.reach_nonneg ..) (by norm_num)
    linarith only [h.high x hx,hw,ht,hs]
  have hh : dist x (g.center r) < g.radius r := mem_ball.mp hx
  linarith only [hh,ht,hs]

theorem original (h : Original X Y S) (hv : Fits w g X Y S V) (hr : r ∈ widths) :
    V r ⊆ X r ∪ Y r ∪ g.disk r :=
  (hv r hr).inside.trans (union_subset_union (h.inside r hr) Subset.rfl)

theorem inside (e : Setup C θ β w l g X Y) (h : Original X Y S)
    (hv : Fits w g X Y S V) (hr : r ∈ widths) :
    V r ⊆ Physical.hull (Loop.Ratio.radius (θ,r)) := by
  intro x hx
  have ht := (Physical.gap_one (ratio_mem (z := (θ,r)) ⟨e.base,hr⟩)).pos
  exact mem_ball_zero_iff.mpr ((e.close hr (original h hv hr hx)).trans
    (lt_add_of_pos_right 1 ht))

end Setup

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
