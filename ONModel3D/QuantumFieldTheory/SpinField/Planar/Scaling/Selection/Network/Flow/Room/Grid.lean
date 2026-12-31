module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed finite grid detects all thick annuli meeting the ball at the insertion point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Metric MeasureTheory
open Volume (Space center dist_center)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {y z : Space} {r l u : ℝ}

def Covers (S : Finset Space) : Prop := ∀ p : Space, ‖p‖ ≤ 3 → ∃ v ∈ S, dist p v < 1

theorem covers_exists : ∃ S : Finset Space, Covers S := by
  obtain ⟨T,_,hT,ht⟩ := (isCompact_closedBall (0:Space) 3).finite_cover_balls
    (show (0:ℝ) < 1 from zero_lt_one)
  refine ⟨hT.toFinset,fun p hp => ?_⟩
  have hv : p ∈ closedBall 0 3 := by rwa [mem_closedBall,dist_zero_right]
  obtain ⟨t,h⟩ := Set.mem_iUnion.mp (ht hv)
  obtain ⟨hm,hb⟩ := Set.mem_iUnion.mp h
  exact ⟨t,hT.mem_toFinset.mpr hm,hb⟩

theorem unit_direction (y z : Space) : ∃ v : Space, ‖v‖ = 1 ∧ dist y z • v = y-z := by
  obtain ⟨w,hw⟩ : ∃ w : Space, w ≠ 0 := exists_ne _
  have h (w : Space) (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  by_cases he : y = z
  · exact ⟨_,h w hw,by rw [he,dist_self,zero_smul,sub_self]⟩
  have hp := sub_ne_zero.mpr he
  exact ⟨_,h _ hp,by rw [dist_eq_norm,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp),one_smul]⟩

theorem offset (hr : 0 < r) (hl : 0 ≤ l) (hw : l+4*r ≤ u)
    (h₁ : l ≤ dist y z + r) (h₂ : dist y z - r ≤ u) :
    ∃ p : Space, ‖p‖ ≤ 3 ∧ l+r ≤ dist (y+r • p) z ∧ dist (y+r • p) z ≤ u-r := by
  let t := max (l+r) (min (dist y z) (u-r))
  have h₃ : l+r ≤ t := le_max_left _ _
  have h₄ : t ≤ u-r := max_le (by linarith only [hw,hr]) (min_le_right _ _)
  have h₅ : t ≤ dist y z + 2*r := max_le (by linarith only [h₁])
    ((min_le_left _ _).trans (by linarith only [hr]))
  have h₆ : dist y z - 2*r ≤ t := le_trans
    (le_min (by linarith only [hr]) (by linarith only [h₂])) (le_max_right _ _)
  obtain ⟨v,hv,he⟩ := unit_direction y z
  let p := ((t-dist y z)/r) • v
  have hp : ‖p‖ ≤ 3 := by
    unfold p
    rw [norm_smul,hv,mul_one,
      Real.norm_eq_abs,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact abs_le.mpr ⟨by linarith only [h₆,hr],by linarith only [h₅,hr]⟩
  have hq : dist (y+r • p) z = t := by
    rw [dist_eq_norm,show y+r • p-z = (y-z)+r • p by rw [add_sub_right_comm],← he]
    unfold p
    rw [smul_smul,mul_div_cancel₀ _ hr.ne',← add_smul,add_sub_cancel,
      norm_smul,hv,mul_one,Real.norm_of_nonneg (by linarith only [hl,hr,h₃])]
  exact ⟨p,hp,h₃.trans_eq hq.symm,hq.le.trans h₄⟩

theorem Covers.hit {S : Finset Space} (h : Covers S) (hr : 0 < r) (hl : 0 ≤ l)
    (hw : l+4*r ≤ u) (h₁ : l ≤ dist y z + r) (h₂ : dist y z-r ≤ u) :
    ∃ v ∈ S, l < dist (y+r • v) z ∧ dist (y+r • v) z < u := by
  obtain ⟨p,hp,h₃,h₄⟩ := offset hr hl hw h₁ h₂
  obtain ⟨v,hv,hd⟩ := h p hp
  have hd' : dist (y+r • p) (y+r • v) < r := by
    rw [dist_add_left,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le,
      ← dist_eq_norm]
    exact mul_lt_of_lt_one_right hr hd
  exact ⟨v,hv,by linarith only [h₃,hd',dist_triangle (y+r • p) (y+r • v) z],
    by linarith only [h₄,hd',dist_triangle_left (y+r • v) z (y+r • p),
      dist_comm (y+r • v) (y+r • p),dist_comm z (y+r • p)]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
