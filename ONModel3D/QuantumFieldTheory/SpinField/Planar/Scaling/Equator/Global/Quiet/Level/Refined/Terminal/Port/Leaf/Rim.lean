module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Sheet
import Mathlib.Tactic.Linarith

/-! The two polar circles and the two cap circles give all supports at a leaf. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Metric Real
open Latitude (belt widths)
open Loop.Ratio (radius)
open Bow.Fan (size offset post unit)
open scoped Pointwise

variable {θ r d s t u w h p : ℝ} {F E : Set ℂ}

theorem contained (g : Bow.Fan.Data θ d r) (s : ℝ) :
    Bow.cap (θ,r) d s ⊆ Physical.hull (radius (θ,r)) := by
  have hh := ratio_mem (z := (θ,r)) ⟨g.base,g.radius⟩
  have hp : 0 < Physical.thickness (radius (θ,r)) :=
    one_div_pos.mpr (add_pos (zero_lt_one.trans hh.1) zero_lt_one)
  rw [g.disk]
  intro z hz
  refine mem_ball.mpr ((dist_triangle z (post θ d s r) 0).trans_lt ?_)
  rw [dist_zero_right,g.norm]
  have hd : dist z (post θ d s r) < Bow.Fan.size θ d r := mem_ball.mp hz
  linarith only [hd,g.range.2,g.gap.2,g.turn.2,hp]

theorem circle (g : Bow.Fan.Data θ d r) (s : ℝ) :
    frontier (Bow.cap (θ,r) d s) ⊆ sphere (post θ d s r) (Bow.Fan.size θ d r) := by
  rw [g.disk]
  exact frontier_ball_subset_sphere

theorem small_offset (g : Bow.Fan.Data θ d r) (hw : w ∈ tiny) (hd : w/10 ≤ d) (s : ℝ) :
    ‖post θ d s r‖ ∈ Icc (w^3) 1 := by
  rw [g.norm]
  have hh := mul_le_mul_of_nonneg_right (show w ≤ 1 from hw.2.trans (by norm_num)) hw.1.le
  exact ⟨by linarith only [hd,g.gap.1,cube hw,hh,hw.1],g.offset_bounds.2.trans (by norm_num)⟩

theorem leaf_rim (g : Bow.Fan.Data θ d r) (hw : w ∈ tiny) (hd : w/10 ≤ d)
    (hs : t = s+w) (hf : frontier F ⊆ Bow.Fan.support θ d r s t)
    (he : frontier E ⊆ Bow.Fan.support θ d r s t) : Support w F E := by
  have hh := small_offset g hw hd s
  have hm : offset θ d r ∈ Icc (w^3) (1/1000) :=
    ⟨hh.1.trans_eq (g.norm s),g.offset_bounds.2⟩
  have hb : Bow.Fan.size θ d r ∈ Icc (1/100:ℝ) 3 :=
    ⟨(by norm_num : (1:ℝ)/100 ≤ 9/100).trans g.range.1,g.range.2.trans (by norm_num)⟩
  have h₁ : Bow.Fan.size θ d r - offset θ d r ∈ Icc (1/100:ℝ) 3 := by
    constructor <;> linarith only [g.range.1,g.range.2,g.offset_bounds.1,g.offset_bounds.2]
  have h₂ : Bow.Fan.size θ d r + offset θ d r ∈ Icc (1/100:ℝ) 3 := by
    constructor <;> linarith only [g.range.1,g.range.2,g.offset_bounds.1,g.offset_bounds.2]
  refine support hw hh (small_offset g hw hd t) ?_ hb h₁ h₂
    (.inr (by linarith only [hm.1,g.offset_bounds.1])) ?_
  · rw [hs]
    exact gap hw (by linarith only [hd,g.gap.1,hw.1]) s
  have hu := union_subset hf he
  rw [Bow.Fan.support,Bow.Fan.ringSet,union_comm (sphere (0:ℂ) _)] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
