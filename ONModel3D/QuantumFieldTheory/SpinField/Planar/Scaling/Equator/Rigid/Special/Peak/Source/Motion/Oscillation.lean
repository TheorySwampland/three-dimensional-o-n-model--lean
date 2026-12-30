module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An integrable bound for the oscillation of a shifted velocity.
Only the location of the antipode varies in the majorant. The
contact singularity stays at the second insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open Cap (singular oppositeCost opposite_nonneg singular_nonneg)

def halfCost (d : ℝ) := d ^ (-(9 / 8) : ℝ)

theorem singular_root {d : ℝ} (hd : 0 < d) : singular d * √d = halfCost d := by
  rw [singular, halfCost, Real.sqrt_eq_rpow, ← Real.rpow_add hd]
  norm_num

namespace WindowBound

variable {n ρ u : ℝ} {a q z : Point 2} (H : WindowBound n)

def coefficient := 4 * (H.R + 1)

def first := singular (chordFloor H.R H.δ) * H.coefficient

def second := singular (chordFloor H.R (1/4)) * (H.coefficient + H.K)

def localCost := H.K * (1 + (H.R + 1)^2)

def major (p z q : Point 2) :=
  (H.first + H.second) * (1 + oppositeCost (chord p z)) + H.localCost * halfCost (chord z q)

theorem coefficient_pos : 0 < H.coefficient := by
  unfold coefficient
  linarith only [H.radius_one]

theorem point_bound (ha : ‖a‖ ≤ H.δ) (hρ : 0 ≤ ρ) (hp : chord (u • (q+a)) z < 4) :
    |speedShift n ρ a z u q| ≤ H.coefficient * (1 + oppositeCost (chord (u • (q+a)) z)) := by
  have he := add_nonneg zero_le_one (opposite_nonneg (u • (q+a)) z)
  by_cases h : speedShift n ρ a z u q = 0
  · rw [h, abs_zero]
    exact mul_nonneg H.coefficient_pos.le he
  have h₁ := (H.support ha h).2
  have h₂ := (Real.sqrt_le_sqrt (quadratic_norm (q+a))).trans
    ((Real.sqrt_sq (norm_nonneg (q+a))).le.trans (norm_add_le _ _))
  have h₃ : 4 * √(quadratic (q+a)) ≤ H.coefficient := by
    unfold coefficient
    linarith only [h₁, h₂, ha, H.small]
  rw [speedShift, speedTest, abs_mul, abs_of_nonneg (Cap.window_range _ _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Cap.window_range _ _).2).trans
    ((velocity_bound hρ hp).trans (mul_le_mul_of_nonneg_right h₃ he))

private theorem fixed_bound (ha : ‖a‖ ≤ H.δ) (hρ : 0 ≤ ρ)
    (hp : chord (u • (q+a)) z < 4) :
    singular (chord 0 q) * |speedShift n ρ a z u q| ≤
      H.first * (1 + oppositeCost (chord (u • (q+a)) z)) := by
  have hd := chordFloor_pos H.R H.gap
  have hm : 0 ≤ singular (chordFloor H.R H.δ) := Real.rpow_nonneg hd.le _
  rw [first, mul_assoc]
  by_cases he : speedShift n ρ a z u q = 0
  · rw [he, abs_zero, mul_zero]
    exact mul_nonneg hm (mul_nonneg H.coefficient_pos.le
      (add_nonneg zero_le_one (opposite_nonneg _ _)))
  obtain ⟨hq, hq'⟩ := H.support ha he
  have hk := far_chord H.gap hq' (show H.δ ≤ dist q 0 by rwa [dist_zero_right])
  rw [Cap.chord_comm q 0] at hk
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hd hk (by norm_num)) (H.point_bound ha hρ hp)
    (abs_nonneg _) hm

private theorem far_bound (ha : ‖a‖ ≤ H.δ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hp : chord (u • (q+a)) z < 4) (h : 1/4 ≤ dist q z) :
    singular (chord z q) * |speedShift n ρ a z u q - speedShift n ρ a z u z| ≤
      H.second * (1 + oppositeCost (chord (u • (q+a)) z)) := by
  have hd := chordFloor_pos H.R (by norm_num : (0 : ℝ) < 1/4)
  have hm : 0 ≤ singular (chordFloor H.R (1/4)) := Real.rpow_nonneg hd.le _
  have ho := opposite_nonneg (u • (q+a)) z
  rw [second, mul_assoc]
  by_cases hh : chordFloor H.R (1/4) ≤ chord z q
  · refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hd hh (by norm_num)) ?_ (abs_nonneg _) hm
    refine (abs_sub _ _).trans ((add_le_add (H.point_bound ha hρ.1 hp)
      (H.center_bound ha hu hρ z)).trans ?_)
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right H.positive (le_add_of_nonneg_right ho))
  have h₁ : speedShift n ρ a z u q = 0 := by
    by_contra he
    rw [Cap.chord_comm] at hh
    exact hh (far_chord (by norm_num) (H.support ha he).2 h)
  have h₂ : speedShift n ρ a z u z = 0 := by
    by_contra he
    exact hh (far_chord (by norm_num) (H.support ha he).2 (by rwa [dist_comm]))
  rw [h₁, h₂, sub_zero, abs_zero, mul_zero]
  exact mul_nonneg hm (mul_nonneg (add_nonneg H.coefficient_pos.le H.positive) (by positivity))

theorem speed_oscillation (ha : ‖a‖ ≤ H.δ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hp : chord (u • (q+a)) z < 4) (hz : z ≠ q) :
    Cap.oscillation z (speedShift n ρ a z u) q ≤ H.major (u • (q+a)) z q := by
  rw [Cap.oscillation, major, add_mul, add_assoc]
  refine add_le_add (H.fixed_bound ha hρ.1 hp) ?_
  rcases le_total (dist q z) (1/4) with h | h
  · have hd := chordFloor_pos H.R (by norm_num : (0 : ℝ) < 1/4)
    have hs : 0 ≤ H.second := mul_nonneg (Real.rpow_nonneg hd.le _)
      (add_nonneg H.coefficient_pos.le H.positive)
    refine le_add_of_nonneg_of_le (mul_nonneg hs
      (add_nonneg zero_le_one (opposite_nonneg _ _))) ?_
    have hh := H.near_bound ha hu hρ h
    rw [Cap.chord_comm q z] at hh
    rw [← singular_root (Cap.chord_positive hz), mul_left_comm, localCost]
    exact mul_le_mul_of_nonneg_left hh (singular_nonneg _ _)
  · exact le_add_of_le_of_nonneg (H.far_bound ha hu hρ hp h)
      (mul_nonneg (mul_nonneg H.positive (by positivity))
        (Real.rpow_nonneg (chord_mem _ _).1 _))

end WindowBound


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
