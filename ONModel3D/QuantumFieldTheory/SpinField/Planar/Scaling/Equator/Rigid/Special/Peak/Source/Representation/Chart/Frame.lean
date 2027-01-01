module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Chart.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choose a fixed frame in which the support lies inside a prescribed radius and the second mark is far from the first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Motion
open Equator.Quiet.Sphere (chord turn turn_twice turn_ne chord_turn smooth_weight)
open Equator.Quiet.Sphere renaming weight → sphereDensity, weight_pos → sphereDensity_pos, factor → scale, factor_pos → scale_pos
open scoped Topology ContDiff
variable {p z x y : Point 2} {ε δ r : ℝ}

def limit (r ε : ℝ) := r/(2*extent (ε/2))

def target (r ε : ℝ) := extent (ε/2)+20000000/limit r ε

def aperture (r ε : ℝ) := min ((ε/4)^2) (4/(1+target r ε ^ 2))

theorem limit_pos (hr : 0 < r) (he : 0 < ε) : 0 < limit r ε :=
  div_pos hr (mul_pos two_pos (extent_pos (half_pos he)))

theorem aperture_pos (r : ℝ) (he : 0 < ε) : 0 < aperture r ε := by
  unfold aperture
  positivity

theorem lower (he : 0 < ε) (hz : ε ≤ chord z x)
    (h : chord p z ≤ aperture r ε) : ε/2 ≤ chord p x := by
  have hh := Real.sqrt_le_iff.mpr
    (show 0 ≤ ε/4 ∧ chord p z ≤ (ε/4)^2 from ⟨by positivity,h.trans (min_le_left ..)⟩)
  have hl := (abs_le.mp (chord_difference x p z)).1
  rw [Cap.chord_comm x p,Cap.chord_comm x z] at hl
  linarith only [hl,hh,hz]

structure FrameAt (r ε δ : ℝ) (p z : Point 2) : Prop where
  radius : 0 < r
  positive : 0 < ε
  gap : 0 < δ
  pole_ne : p ≠ 0
  separated : ε ≤ chord 0 z
  between : chord p z ∈ Icc δ (aperture r ε)

namespace FrameAt

variable (h : FrameAt r ε δ p z)
include h

theorem right : z ≠ p := fun he => by
  have h₀ := h.between.1
  rw [he,Cap.chord_self] at h₀
  exact h.gap.not_ge h₀

theorem mark : z ≠ 0 := fun he => by
  have h₀ := h.separated
  rw [he,Cap.chord_self] at h₀
  exact h.positive.not_ge h₀

theorem origin : ‖turn p 0‖ ≤ extent (ε/2) :=
  turn_bound (half_pos h.positive) (lower h.positive (by rw [Cap.chord_comm]; exact h.separated)
    h.between.2)

theorem distant : ‖point p (limit r ε) z‖ ∈
    Icc 20000000 (limit r ε * (extent δ + extent (ε/2))) := by
  have ht := limit_pos h.radius h.positive
  rw [point,norm_smul,Real.norm_of_nonneg ht.le]
  have hn : target r ε ≤ ‖turn p z‖ := turn_far h.right (h.between.2.trans (min_le_right ..))
  constructor
  · rw [mul_comm,← div_le_iff₀ ht]
    unfold target at hn
    linarith only [hn,h.origin,norm_le_norm_sub_add (turn p z) (turn p 0)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add (turn_bound h.gap h.between.1) h.origin)) ht.le

theorem pay : payment p (limit r ε) z ≤
    sphereDensity 3 z * (limit r ε ^ 6 * scale p 0 ^ 3 * floor (extent δ)) := by
  have hp := scale_pos h.pole_ne.symm
  have hz := scale_pos h.right
  have hf := floor_cost (turn_bound h.gap h.between.1)
  have hw := Equator.Quiet.Sphere.weight_turn 3 h.right
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hw
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,← hw]
  convert mul_le_mul_of_nonneg_left hf (show 0 ≤ payment p (limit r ε) z by
    unfold payment; positivity) using 1 <;> unfold payment <;> ring

end FrameAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Chart
end
