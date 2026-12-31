module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Drift
import Mathlib.Tactic.Linarith

/-! A point away from the two windows moves with the original
region. A point close to either window enters every supporting
region before the prescribed radial increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Set Metric Real
open Latitude (widths)
open Bow.Fan (Chart Steady reach)
open Edge (deep)
open Terminal (view)

variable {C θ β w l r s : ℝ} {g : Chart} {X Y S U V : ℝ → Set ℂ} {x : ℂ}

theorem move_tip {p : ℝ → ℂ} (hp : Steady 50000 p)
    (hr : r ∈ widths) (hs : s ∈ widths) (he : r < s)
    (hx : dist x (adjustment θ r s • x) ≤ 6*(s-r)) :
    dist x (p r) ≤ dist (adjustment θ r s • x) (p s) + 50006*(s-r) := by
  have hv := hp s hs r hr
  rw [abs_of_pos (sub_pos.mpr he)] at hv
  linarith only [hv,hx,dist_triangle x (adjustment θ r s • x) (p r),
    dist_triangle (adjustment θ r s • x) (p s) (p r)]

namespace Setup

theorem later (e : Setup C θ β w l g X Y) (hh : Original X Y S)
    (hu : Fits w g X Y S U) (hv : Fits w g X Y S V)
    (hr : r ∈ widths) (hs : s ∈ widths) (he : r+C*w^2 < s) :
    view θ r (V r) ⊆ view θ s (U s) := by
  rintro _ ⟨x,hx,rfl⟩
  have hy := original hh hv hr hx
  have h₁ := mul_le_mul_of_nonneg_right e.cost (sq_nonneg w)
  have h₂ := mul_le_mul_of_nonneg_right e.cost e.tiny.1.le
  have ho : r < s := by linarith only [h₁,he,sq_nonneg w]
  have ha := (shift e.base hr hs ho).1
  apply scaled e.base hs

  by_cases hc : reach (g.start r) (g.finish r) x ≤ 3*w + 50006*(s-r)
  · have hm : r + C/10*w*reach (g.start r) (g.finish r) x < s := by
      have hl := mul_le_mul_of_nonneg_right e.short (sub_nonneg.mpr ho.le)
      have ht := mul_le_mul_of_nonneg_right e.small (sub_nonneg.mpr ho.le)
      have hp : 0 ≤ C*w := by linarith only [h₂,e.tiny.1]
      linarith only [he,ho,hl,ht,mul_le_mul_of_nonneg_left hc hp]
    obtain ⟨hi,hj⟩ := e.joint.later _ hr _ hs x hy hm
    refine (hu s hs).includes ⟨hh.sheet.radial _ hs _ (hh.includes s hs hi) _ ha,?_⟩
    have hk : Convex ℝ (g.disk s) := convex_ball _ _
    simpa using hk hj (e.joint.origin s hs) ha.1 (sub_nonneg.mpr ha.2)
      (show adjustment θ r s + (1-adjustment θ r s) = 1 by linarith)
  have hd := drift e.base hr hs ho (e.close hr hy)
  have hf := (e.cutters hr).outer
  have hg := (e.cutters hs).outer
  have hx' := ((hv r hr).fixed x (by linarith only [hf,not_le.mp hc,ho])).mp hx
  apply ((hu s hs).fixed _ ?_).mpr
  · exact hh.sheet.radial _ hs _ (hh.sheet.nested _ hr _ hs ho (subset_closure hx')) _ ha
  obtain ⟨hm,hn⟩ := lt_min_iff.mp (not_le.mp hc)
  exact lt_min
    (by linarith only [hg,hm,move_tip e.sweep.start hr hs ho hd])
    (by linarith only [hg,hn,move_tip e.sweep.finish hr hs ho hd])

end Setup

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
