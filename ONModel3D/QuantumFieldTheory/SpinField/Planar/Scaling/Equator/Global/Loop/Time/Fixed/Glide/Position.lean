module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Definition
public import UniqueCFT.Entropy.Loop.Fillet.Axis
public import UniqueCFT.Entropy.Loop.Fillet.Tangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Position of the moving junction and bounds for an isolated profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

namespace Glide

open UniqueCFT.Entropy.Sweep.Shoulder (drop rise)
open UniqueCFT.Entropy.Sweep.Shoulder.Fillet (phase)
open UniqueCFT.Entropy.Sweep.Shoulder.Fillet

variable {r s X L a t x c : ℝ}

theorem turn_range (hL : L ∈ Ioc (0:ℝ) (1/2)) (ht : t ∈ Icc 0 L) :
    L-t ∈ Icc (0:ℝ) (1/2) :=
  ⟨sub_nonneg.mpr ht.2,(sub_le_self _ ht.1).trans hL.2⟩

theorem joint_range (hX : 0 < X) (hL : L ∈ Ioc (0:ℝ) (1/2)) (ha : a ∈ Icc 0 L) :
    jointX X L a ∈ Icc (-(X*sin L)) 0 ∧ jointY X L a ∈ Icc 0 (rise X L) := by
  have hu := sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans ha.1) (axis_angle_small hL).le ha.2
  have hv := angle_sin ⟨ha.1,ha.2.trans hL.2⟩
  have hw := cos_le_cos_of_nonneg_of_le_pi ha.1 (axis_angle_pi hL).le ha.2
  unfold jointX jointY rise
  rw [mul_sub]
  exact ⟨⟨by linarith only [mul_nonneg hX.le hv],
    sub_nonpos.mpr (mul_le_mul_of_nonneg_left hu hX.le)⟩,
    mul_nonneg hX.le (sub_nonneg.mpr hw),
    mul_le_mul_of_nonneg_left (sub_le_sub (cos_le_one a) le_rfl) hX.le⟩

theorem fall_left (hs : 0 < s) (hx : x ≤ c) : fall s c x = 0 := by
  rw [fall,max_eq_left (sub_nonpos.mpr hx),drop,zero_pow (by decide : (2:ℕ) ≠ 0),
    sub_zero,sqrt_sq hs.le,sub_self]

theorem fall_range (hs : 0 < s) (ha : a ∈ Icc (0:ℝ) (1/2)) (hx : x-c ≤ s*sin a) :
    fall s c x ∈ Icc 0 (rise s a) :=
  Shoulder.drop_range hs ⟨le_max_left _ _,max_le (mul_nonneg hs.le (angle_sin ha)) hx⟩

theorem fall_end (hs : 0 < s) (ha : a ∈ Icc (0:ℝ) (1/2)) (hx : x-c = s*sin a) :
    fall s c x = rise s a := by
  rw [fall,hx,max_eq_right (mul_nonneg hs.le (angle_sin ha)),rise,
    drop_sin hs ((show (0:ℝ) ≤ 1/2 by norm_num).trans (cos_lower ha))]

theorem corner_nonneg (hs : 0 < s) (hL : L ∈ Ioc (0:ℝ) (1/2)) (hx : x ≤ 0) :
    0 ≤ corner s L x := by
  rw [corner,ite_eq_left hx]
  exact sub_nonneg.mpr (fall_range (x := x) (c := -(s*sin L)) hs (Ioc_subset_Icc_self hL)
    (by linarith only [hx])).2

theorem corner_flat (hs : 0 < s) (hL : L ∈ Ioc (0:ℝ) (1/2)) (hx : x ≤ -(s*sin L)) :
    corner s L x = rise s L := by
  rw [corner,ite_eq_left (hx.trans (neg_nonpos.mpr (mul_pos hs (axis_angle_sin hL)).le)),
    fall_left hs hx,sub_zero]

theorem corner_end (hs : 0 < s) (hL : L ∈ Ioc (0:ℝ) (1/2)) (hx : 0 ≤ x) :
    corner s L x = -x*tan L := by
  rcases hx.eq_or_lt with rfl|h
  · rw [corner,ite_eq_left le_rfl,fall_end hs (Ioc_subset_Icc_self hL)
      (show 0 - -(s*sin L) = s*sin L by ring),sub_self,neg_zero,zero_mul]
  rw [corner,ite_eq_right (not_le.mpr h)]

end Glide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
