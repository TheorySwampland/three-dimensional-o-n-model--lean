module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The right ray is fixed and the contact point has the same value
from both sides. The slide runs between the two isolated profiles. -/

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

theorem left_turn (ht : t ∈ Icc 0 L) : L-t ∈ Icc 0 L :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

theorem before (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2)) (ha : a ∈ Icc 0 L) :
    -(X*sin L) ≤ jointX X L a - r*sin a := by
  unfold jointX
  linarith only [mul_le_mul_of_nonneg_right hX (angle_sin ⟨ha.1,ha.2.trans hL.2⟩)]

theorem track_flat (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Icc 0 L) (hx : x ≤ -(X*sin L)) :
    track r X L t x = jointY X L (L-t) + rise r (L-t) := by
  have ha := left_turn ht
  have hj := (joint_range (hr.trans_le hX) hL ha).1.1
  rw [track,ite_eq_left (hx.trans hj),wing,
    fall_left hr (hx.trans (before hX hL ha)),sub_zero]

theorem corner_cross (hX : 0 < X) (hL : L ∈ Ioc (0:ℝ) (1/2)) (ha : a ∈ Icc 0 L) :
    corner X L (jointX X L a) = jointY X L a := by
  rw [corner,ite_eq_left (joint_range hX hL ha).1.2,fall_end hX
    (show a ∈ Icc 0 (1/2:ℝ) from ⟨ha.1,ha.2.trans hL.2⟩)
    (show jointX X L a - -(X*sin L) = X*sin a by unfold jointX; ring)]
  unfold rise jointY
  ring

theorem track_right (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Icc 0 L) (hx : jointX X L (L-t) ≤ x) :
    track r X L t x = corner X L x := by
  rcases hx.eq_or_lt with rfl|h
  · rw [track,ite_eq_left le_rfl,corner_cross (hr.trans_le hX) hL (left_turn ht),wing,
      fall_end hr (turn_range hL ht) (by ring)]
    ring
  rw [track,ite_eq_right (not_le.mpr h)]

theorem track_end (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Icc 0 L) (hx : 0 ≤ x) : track r X L t x = -x*tan L := by
  rw [track_right hr hX hL ht ((joint_range (hr.trans_le hX) hL (left_turn ht)).1.2.trans hx),
    corner_end (hr.trans_le hX) hL hx]

theorem track_first (r X L : ℝ) : track r X L 0 = corner r L := by
  funext x
  simp only [track,sub_zero,jointX,jointY,sub_self,mul_zero,wing,corner,
    zero_add,zero_sub]
  split <;> rfl

theorem track_last (hr : 0 < r) (hX : r ≤ X) (hL : L ∈ Ioc (0:ℝ) (1/2)) :
    track r X L L = corner X L := by
  funext x
  have ht := right_mem_Icc.mpr hL.1.le
  rcases le_total x (-(X*sin L)) with hx|hx
  · rw [track_flat hr hX hL ht hx,corner_flat (hr.trans_le hX) hL hx,sub_self]
    simp only [jointY,rise,cos_zero,sub_self,mul_zero,add_zero]
  exact track_right hr hX hL ht (by simpa only
    [jointX,sub_self,sin_zero,zero_sub,mul_neg] using hx)

end Glide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
