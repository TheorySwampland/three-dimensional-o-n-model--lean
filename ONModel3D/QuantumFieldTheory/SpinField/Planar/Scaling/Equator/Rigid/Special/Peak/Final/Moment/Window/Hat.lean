module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split a nonnegative sensor into a local part and a residual part of the same regularity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Metric
open QFTInfra.Foundation (Point)

namespace Test

variable {x p : Point 2} {g : Point 2 → ℝ}

def hat (p y : Point 2) := min (max (2 - 4 * dist y p) 0) 1

theorem hat_mem (p y : Point 2) : hat p y ∈ Icc 0 1 :=
  ⟨le_min (le_max_right ..) zero_le_one,min_le_right ..⟩

theorem hat_flat {p y : Point 2} (h : y ∈ ball p (1/4)) : hat p y = 1 := by
  rw [hat,min_eq_right]
  exact (show 1 ≤ 2 - 4 * dist y p by linarith only [mem_ball.mp h]).trans (le_max_left ..)

theorem hat_support (p : Point 2) : Function.support (hat p) ⊆ closedBall p (1/2) := by
  intro y hy
  by_contra hn
  rw [mem_closedBall,not_le] at hn
  exact hy (by rw [hat,max_eq_right (by linarith only [hn]),min_eq_left zero_le_one])

theorem hat_smooth (p y z : Point 2) :
    |hat p y - hat p z| ≤ 4 * dist y z^(1/8:ℝ) := by
  have hy := hat_mem p y
  have hz := hat_mem p z
  by_cases hd : 1 ≤ dist y z
  · have ht := one_le_rpow hd (by norm_num : (0:ℝ) ≤ 1/8)
    exact abs_sub_le_iff.mpr ⟨by linarith only [ht,hy.2,hz.1],by linarith only [ht,hz.2,hy.1]⟩
  by_cases he : y = z
  · subst z
    simp only [sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (rpow_nonneg dist_nonneg _)
  have hh := Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) (le_of_not_ge hd)
    (show (1/8:ℝ) ≤ 1 by norm_num)
  rw [rpow_one] at hh
  unfold hat
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [show 2-4*dist y p-(2-4*dist z p) = -(4*(dist y p-dist z p)) by ring,
      abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_mul_of_nonneg_left ((abs_dist_sub_le ..).trans hh) (by norm_num)
  simp only [sub_self,abs_zero]
  exact mul_nonneg (by norm_num) (rpow_nonneg dist_nonneg _)

def patch (g h : Point 2 → ℝ) := fun y => h y * g y / 5

theorem patch_support {h : Point 2 → ℝ} :
    Function.support (patch g h) ⊆ Function.support g ∩ Function.support h := by
  intro y hy
  exact ⟨fun he => hy (by simp [patch,he]),fun he => hy (by simp [patch,he])⟩

theorem patch_nonneg {h : Point 2 → ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) : 0 ≤ patch g h :=
  fun y => div_nonneg (mul_nonneg (hh y) (hg y)) (by norm_num)

end Test

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
