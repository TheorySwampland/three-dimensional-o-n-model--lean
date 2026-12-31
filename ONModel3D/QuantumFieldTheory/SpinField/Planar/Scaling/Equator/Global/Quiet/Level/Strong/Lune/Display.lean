module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Curvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The inner and outer arcs give exactly the exterior condition on
their own frames. Both displays use the same fixed spherical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune

open Set Real Metric Biarc
open Loop (patch)
open Refined.Table (innerRadius outerRadius annulus)
open Strong.Opening (exterior frameCharge)
open Strong.Hinge (arc Display Paid)

variable {z : ℝ × ℝ} {x y : ℂ} {l b : ℝ}

theorem room (hy : ‖y‖ ≤ 26/5) (hx : ‖stereo x - stereo y‖ ≤ 1/1000000) :
    dist x y < 1/1000 := by
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [Chord.distance_sq,div_le_iff₀ (by positivity)] at h₁
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add x y) 2
  have h₃ : ‖x‖^2 ≤ 2*‖x-y‖^2 + 2*‖y‖^2 := by
    linarith only [h₂,sq_nonneg (‖x-y‖-‖y‖)]
  have h₄ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 4+‖x‖^2 by positivity)
  rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/1000)]
  linarith only [h₀,h₁,h₃,h₄]

theorem arc_mem (hz : z ∈ patch) (i : End) :
    x ∈ arc (oriented hz i) (curvature i.1 (angle z i.1)) ↔
      if i.1 then outerRadius z < ‖x‖ else ‖x‖ < innerRadius z := by
  change 0 < (oriented hz i).score _ (stereo x) ↔ _
  have hh := interval_in (angle_mem hz i.1)
  have hs := sin_pos_of_pos_of_lt_pi hh.1 hh.2
  rw [score_eq]
  rcases i with ⟨i,k⟩
  cases i
  · rw [show sign false = -1 from rfl,neg_div,neg_mul,← mul_neg,neg_sub,mul_pos_iff_of_pos_left
      (one_div_pos.mpr hs),sub_pos,height_lt,marker_norm hz]
    rfl
  rw [show sign true = 1 from rfl,mul_pos_iff_of_pos_left (one_div_pos.mpr hs),
    sub_pos,height_lt,marker_norm hz]
  rfl

theorem condition (hz : z ∈ patch) (i : End) :
    exterior (annulus z) ∩ frame z i =
      arc (oriented hz i) (curvature i.1 (angle z i.1)) ∩ frame z i := by
  ext x
  rw [exterior,Refined.Table.closure_annulus hz,compl_inter,compl_compl,
    mem_inter_iff,mem_inter_iff,mem_union,mem_compl_iff,mem_closedBall_zero_iff,not_le,
    mem_ball_zero_iff,arc_mem hz]
  by_cases h : x ∈ frame z i
  · have hh := abs_norm_sub_norm_le x (marker z i)
    rw [marker_norm hz,← dist_eq_norm] at hh
    obtain ⟨hl,hu⟩ := abs_lt.mp (hh.trans_lt (mem_ball.mp h))
    simp only [h,and_true]
    split
    next he =>
      rw [angle,ite_eq_left he] at hl
      exact or_iff_left (show ¬ ‖x‖ < innerRadius z by
          change -(1/1000) < ‖x‖-outerRadius z at hl
          linarith only [margin hz,hl])
    next he =>
      rw [angle,ite_eq_right he] at hu
      exact or_iff_right (show ¬ outerRadius z < ‖x‖ by
        change ‖x‖-innerRadius z < 1/1000 at hu
        linarith only [margin hz,hu])
  simp [h]

theorem display (hz : z ∈ patch) (hl : l ≤ 1/1000000)
    (hb : 200*b ≤ l/1000000) (i : End) :
    Display (oriented hz i) (curvature i.1 (angle z i.1)) l (3000*b) (frame z i) (piece z b i) := by
  have hm := (marker_norm hz i).trans_le (radius_bounds (angle_mem hz i.1)).2
  refine ⟨?_,isOpen_ball,?_,piece_open _ _ _,?_,?_⟩
  · change -(3/4:ℝ) ≤ stereo (marker z i) 0
    rw [stereo_zero,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hm 2]
  · intro x hx
    exact room hm ((show ‖stereo x-stereo (marker z i)‖ < l from hx).le.trans hl)
  · intro x hx
    have hd := mem_ball.mp hx.1
    rw [dist_eq_norm] at hd
    exact (Chord.contract x _).trans_lt (hd.trans_le hb)
  intro x hx
  have hd := mem_ball.mp hx.1
  rw [dist_eq_norm] at hd
  refine ⟨?_,le_of_not_gt fun h => ?_⟩
  · let a := curvature i.1 (angle z i.1)
    have hc : a ∈ Hinge.zone := curvature_mem _ (angle_mem hz _)
    have ha : -a ∈ Chord.angles :=
      ⟨by linarith only [hc.2],by linarith only [hc.1]⟩
    have hh := Chord.near_score (y := x) (z := marker z i) (oriented hz i) ha
    rw [neg_neg,show (oriented hz i).score a (stereo (marker z i)) = 0 by
      unfold a; rw [score_eq,sub_self,mul_zero],sub_zero] at hh
    exact le_trans (show -(3000*b) ≤ -(13 * ‖x-marker z i‖) by
      linarith only [hd,norm_nonneg (x-marker z i)]) (abs_le.mp hh).1
  have hy : x ∈ exterior (annulus z) ∩ frame z i := by
    rw [condition hz]
    exact ⟨h,ball_subset_ball (by linarith only [hb,hl] : 200*b ≤ 1/1000) hx.1⟩
  exact hy.1 (subset_closure hx.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
