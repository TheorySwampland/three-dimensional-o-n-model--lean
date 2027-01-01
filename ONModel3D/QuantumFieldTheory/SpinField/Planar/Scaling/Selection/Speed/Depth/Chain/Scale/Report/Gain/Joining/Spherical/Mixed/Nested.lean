module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Tube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Determine returnability in the chart of any enclosing chain
directly from the common chart. No cost is accumulated along
the intervening levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

namespace Graph

variable {g : Graph} {A B D : ℝ} {w z : Atlas.Space} {i j : Fin g.word.1}

local notation "rad" => QFTInfra.Foundation.radius

variable (hc : g.Clearance (D/2) B w)
    (hd : 16*A ≤ D) (ha : 4096 ≤ A) (hb : 1 ≤ B) (hw : ‖w‖ = 1)
    (hi : Within A B ((g.place w).2 i) ((g.place w).2 j))
include hc hd ha hb hw hi

theorem nested :
    dist (g.point i) (g.point j) ≤ 8*g.finalScale B j ∧
      g.finalScale B i ≤ g.finalScale B j := by
  have hd' : 16 ≤ D := by linarith only [ha,hd]
  have ha' : 1 ≤ A := by linarith only [ha]
  have hs := hc.safe (by linarith) hb
  have he := ((Item.hole_le ha' ((g.place w).2 j)).trans (Item.first_le hb _))
  unfold Within at hi
  have hl := Item.last_pos hb ((g.place w).2 i)
  have hm : dist (g.point i) (g.point j) ≤ 8*g.finalScale B j := by
    rw [← hs.chart hb hw i]
    exact hc.near hd' hb hw j _ (by
      linarith only [hi,he,mul_pos (one_pos.trans_le ha') hl,Item.last_pos hb ((g.place w).2 j)])
  have hu : g.slope w i ≤ 2*g.slope w j := by
    have hh := hs.compare hb hw j i
    rw [dist_comm (g.point j) (g.point i)] at hh
    linarith only [hh,hm,hc.margin hd ha' hb hw j,
      mul_le_mul_of_nonneg_right ha (final_pos (g := g) hb j).le,final_pos (g := g) hb j]
  have hx : 4*((g.place w).2 i).last B ≤ ((g.place w).2 j).last B := by
    have ht : 0 ≤ rad (((g.place w).2 i).center - ((g.place w).2 j).center) := Real.sqrt_nonneg _
    linarith only [hi,he,ht,mul_le_mul_of_nonneg_right ha hl.le,hl]
  refine ⟨hm,?_⟩
  rw [← g.slope_scale w B i,← g.slope_scale w B j]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (g.slope_pos w i).le hu 2) hl.le).trans
    (by linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (g.slope w j))])

theorem under (h : g.Internal D B) : g.Allows B i (g.pole j) := by
  obtain ⟨h₁,h₂⟩ := nested hc hd ha hb hw hi
  apply h.allows (by linarith only [hd,ha]) hb
  have ht := dist_triangle (g.point j) (g.point i) (-g.pole j)
  rw [dist_comm (g.point j) (g.point i)] at ht
  have h₃ : 32 ≤ D := by linarith only [ha,hd]
  linarith only [h₁,h₂,ht,h j,mul_le_mul_of_nonneg_right h₃ (final_pos (g := g) hb j).le,
    final_pos (g := g) hb j]

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
