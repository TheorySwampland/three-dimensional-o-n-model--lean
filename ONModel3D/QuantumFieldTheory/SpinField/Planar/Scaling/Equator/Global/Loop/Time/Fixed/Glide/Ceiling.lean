module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Edge
import Mathlib.Tactic.Linarith

/-! The left plateau bounds the entire profile from above, while the
changing part stays on the nonnegative side of the terminal level. -/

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

theorem fall_mono {y : ℝ} (s c : ℝ) (h : x ≤ y) : fall s c x ≤ fall s c y := by
  unfold fall drop
  exact sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left
    (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub h (le_refl c))) 2)
    _)) _

theorem ray_nonpos (hL : L ∈ Ioc (0:ℝ) (1/2)) (hx : 0 ≤ x) : -x*tan L ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx)
    (tan_pos_of_pos_of_lt_pi_div_two hL.1 (axis_angle_small hL)).le

theorem corner_ceiling (hs : 0 < s) (hL : L ∈ Ioc (0:ℝ) (1/2)) (x : ℝ) :
    corner s L x ≤ rise s L := by
  rcases le_total x 0 with hx|hx
  · rw [corner,ite_eq_left hx]
    exact sub_le_self _ (fall_range (x := x) (c := -(s*sin L)) hs
      (Ioc_subset_Icc_self hL) (by linarith only [hx])).1
  rw [corner_end hs hL hx]
  exact (ray_nonpos hL hx).trans (Shoulder.rise_nonneg hs.le _)

theorem corner_after (hX : 0 < X) (hL : L ∈ Ioc (0:ℝ) (1/2)) (ha : a ∈ Icc 0 L)
    (hx : jointX X L a ≤ x) : corner X L x ≤ jointY X L a := by
  rcases le_total x 0 with he|he
  · rw [← corner_cross hX hL ha,corner,corner,ite_eq_left he,
      ite_eq_left (joint_range hX hL ha).1.2]
    exact sub_le_sub le_rfl (fall_mono _ _ hx)
  rw [corner_end hX hL he]
  exact (ray_nonpos hL he).trans (joint_range hX hL ha).2.1

theorem track_ceiling (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Icc 0 L) (x : ℝ) :
    track r X L t x ≤ jointY X L (L-t) + rise r (L-t) := by
  unfold track
  split
  · rename_i hx
    unfold wing
    exact sub_le_self _ (fall_range (x := x) (c := jointX X L (L-t) - r*sin (L-t))
      hr (turn_range hL ht) (by linarith only [hx])).1
  exact (corner_after (hr.trans_le hX) hL (left_turn ht) (le_of_not_ge ‹_›)).trans
    (le_add_of_nonneg_right (Shoulder.rise_nonneg hr.le _))

theorem track_nonneg (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Icc 0 L) (hx : x ≤ 0) :
    0 ≤ track r X L t x := by
  unfold track
  split
  · rename_i hj
    unfold wing
    exact sub_nonneg.mpr ((fall_range (x := x) (c := jointX X L (L-t) - r*sin (L-t))
      hr (turn_range hL ht) (by linarith only [hj])).2.trans
        (le_add_of_nonneg_left (joint_range (hr.trans_le hX) hL (left_turn ht)).2.1))
  exact corner_nonneg (hr.trans_le hX) hL hx

end Glide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
