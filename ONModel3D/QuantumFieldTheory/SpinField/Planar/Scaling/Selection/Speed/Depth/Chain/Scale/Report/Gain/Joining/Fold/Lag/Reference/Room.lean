module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Domain
import Mathlib.Tactic.Linarith

/-! The two reference holes, the physical insertion and both translated copies of the remaining leg fit in a single enlarged box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Critical Finset

variable {N j d : ℕ} {z v c : Site}

def Room (N j : ℕ) (z : Site) (d : ℕ) (v : Site) : Prop :=
  ‖z‖ + 2*(d:ℝ) + ‖v‖ + (↑(j^2:ℕ) : ℝ) ≤ N

theorem contain (h : ‖c‖ + (↑(j^2:ℕ) : ℝ) ≤ N) :
    StatisticalMechanics.move c (box (j^2)) ⊆ box N := by
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
  exact mem_box_norm.mpr ((norm_add_le c a).trans
    ((add_le_add le_rfl (mem_box_norm.mp ha)).trans h))

namespace Room
variable (h : Room N j z d v)
include h

theorem size : d ≤ N := by
  unfold Room at h
  exact Nat.cast_le (α := ℝ) |>.mp (by
    linarith only [h,norm_nonneg z,norm_nonneg v,Nat.cast_nonneg (α := ℝ) d,
      Nat.cast_nonneg (α := ℝ) (j^2)])

theorem plus : z + Survey.axis d ∈ box N := by
  refine mem_box_norm.mpr ((norm_add_le ..).trans ?_)
  rw [Magnet.norm_axis]
  unfold Room at h
  linarith only [h,norm_nonneg v,Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) (j^2)]

theorem minus : z - Survey.axis d ∈ box N := by
  refine mem_box_norm.mpr ((norm_sub_le ..).trans ?_)
  rw [Magnet.norm_axis]
  unfold Room at h
  linarith only [h,norm_nonneg v,Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) (j^2)]

theorem target : ‖z+v‖ ≤ N ∧ StatisticalMechanics.move (z+v) (box (j^2)) ⊆ box N := by
  unfold Room at h
  have hu : ‖z+v‖ + (↑(j^2:ℕ) : ℝ) ≤ N := by
    linarith only [norm_add_le z v,h,Nat.cast_nonneg (α := ℝ) d]
  exact ⟨(le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hu,contain hu⟩

theorem origin : StatisticalMechanics.move 0 (box (j^2)) ⊆ box N := by
  apply contain
  rw [norm_zero]
  unfold Room at h
  linarith only [h,norm_nonneg v,norm_nonneg z,Nat.cast_nonneg (α := ℝ) d]

theorem relative {a : Site} (ha : ‖a‖ ≤ d + ‖v‖) :
    ‖a‖ ≤ N ∧ StatisticalMechanics.move a (box (j^2)) ⊆ box N ∧ (0-a ∈ box N) ∧ (Survey.axis d - a ∈ box N) := by
  unfold Room at h
  have hd := Nat.cast_nonneg (α := ℝ) d
  have hj := Nat.cast_nonneg (α := ℝ) (j^2)
  have hz := norm_nonneg z
  have h₀ : ‖a‖ ≤ N := by linarith only [ha,h,hd,hj,hz]
  refine ⟨h₀,contain (by linarith only [ha,h,hd,hz]),?_,?_⟩
  · rwa [zero_sub,mem_box_norm,norm_neg]
  refine mem_box_norm.mpr ((norm_sub_le ..).trans ?_)
  rw [Magnet.norm_axis]
  linarith only [ha,h,hj,hz]

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
