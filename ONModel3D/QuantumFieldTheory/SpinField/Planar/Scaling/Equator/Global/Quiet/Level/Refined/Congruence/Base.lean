module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Sleeve
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Base window for an elementary rotation. Its physical radius
decreases with the angular radius, and its inner disk contains
both targets and a fixed gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Metric Real
open Refined.Latitude (belt widths widths_pos)

variable {θ r s : ℝ}

def normal (k : ℝ) (g : ℂ → ℂ) (z : ℂ) := k⁻¹ • g (k • z)

def pattern (θ r : ℝ) := ball (0:ℂ) ((7-r)/Level.orbit (θ,r))

structure OpenChart (φ : ℂ → ℂ) : Prop where
  injective : InjOn φ (ball 0 4)
  opened : ∀ A ⊆ ball 0 4, IsOpen A → IsOpen (φ '' A)
  closed : ∀ A ⊆ ball 0 4, closure (φ '' A) = φ '' closure A

theorem size_orbit (ht : θ ∈ belt) (hr : r ∈ widths) :
    Level.orbit (θ,r) ∈ Icc (19/10) (24/10) := by
  have he := Latitude.sum_pos ht hr
  change 19/10 ≤ 2*sin θ/(cos r+cos θ) ∧ 2*sin θ/(cos r+cos θ) ≤ 24/10
  rw [le_div_iff₀ he,div_le_iff₀ he]
  constructor <;> linarith only [Aim.sin_lower ht,Aim.cos_width hr,
    abs_le.mp (Aim.cos_bound ht),sin_le_one θ,cos_le_one r]

theorem grow_orbit (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths) (hrs : r < s) :
    Level.orbit (θ,r) ≤ Level.orbit (θ,s) := by
  exact div_le_div_of_nonneg_left (mul_pos two_pos (Latitude.sin_pos_belt ht)).le
    (Latitude.sum_pos ht hs) (add_le_add (cos_le_cos_of_nonneg_of_le_pi (widths_pos hr).le
      (by linarith only [hs.2,pi_gt_three]) hrs.le) le_rfl)

theorem size_pattern (ht : θ ∈ belt) (hr : r ∈ widths) :
    (7-r)/Level.orbit (θ,r) ∈ Icc (27/10) (7/2) := by
  have he := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  rw [mem_Icc,le_div_iff₀ he,div_le_iff₀ he]
  constructor <;> linarith only [(size_orbit ht hr).1,(size_orbit ht hr).2,hr.1,hr.2]

theorem pattern_sleeve (ht : θ ∈ belt) : Sleeve (pattern θ) := by
  refine ⟨fun _ _ => isOpen_ball,fun r hr => ball_subset_ball ?_,fun r hr => ball_subset_ball ?_,
    fun r hr => Transverse.Circles.ball _ ?_,?_⟩
  · linarith only [(size_pattern ht hr).1]
  · linarith only [(size_pattern ht hr).2]
  · linarith only [(size_pattern ht hr).1]
  intro r hr s hs hrs
  have hp := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  exact closure_ball_subset_closedBall.trans (closedBall_subset_ball
    ((div_le_div_of_nonneg_left (by linarith only [hs.2] : 0 ≤ 7-s)
      hp (grow_orbit ht hr hs hrs)).trans_lt (div_lt_div_of_pos_right (sub_lt_sub_left hrs _) hp)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
