module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Frame

/-!
# Two macroscopic separation estimates for the edge tubes

The side walls are read from the distant original shell. At a fixed
arm width only the much shorter remaining root is removed, and its
clearance from the output section is proportional to this arm width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

namespace Cross

open Slide (Arm coord)


variable {n w v : ℕ} {x y : Site}

theorem gap_norm {a b : ℝ} (hx : a ≤ ‖x‖) (hy : ‖y‖ ≤ b) : a - b ≤ ‖x-y‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub x y 0
  rw [sub_zero, sub_zero] at h
  linarith

theorem wall_far (hn : 1 ≤ n) (hy : y ∈ cubeWall n) : (n : ℝ) - 1 < ‖y‖ := by
  have h := lt_of_not_ge (mt mem_box_norm.mpr (Finset.mem_sdiff.mp hy).2)
  rwa [Nat.cast_sub hn, Nat.cast_one] at h

theorem output_far (hy : y ∈ unionOf (output (n/2) w)) :
    ((n / 2 + 4*w : ℕ) : ℝ) ≤ ‖y‖ := by
  obtain ⟨i, hi⟩ := mem_unionOf.mp hy
  have h := (mem_slab.mp hi).1
  refine le_trans ?_ (norm_le_pi_norm y i.1)
  rw [Int.norm_eq_abs]
  have he : coord i y ≤ |y i.1| := by
    unfold coord
    split
    · exact le_abs_self _
    · exact neg_le_abs _
  simpa only [Int.cast_natCast, Int.cast_abs] using
    (Int.cast_le (R := ℝ)).mpr (h.trans he)

namespace Frame

variable (h : Frame n w)
include h

theorem inner_gap (hx : x ∈ ribbon (n / 2) v) (hy : y ∈ box (16 * scale n)) :
    (1/4 : ℝ) * n ≤ ‖x-y‖ := by
  refine le_trans ?_ (gap_norm (ribbon_far hx) (mem_box_norm.mp hy))
  have hw := h.wide
  have hn := h.short
  have he : n + 4 * (1 + 16 * scale n) ≤ 4 * (n/2) := by unfold scale; omega
  have ht : (n : ℝ) + 4 * (1 + ((16 * scale n : ℕ) : ℝ)) ≤ 4 * ((n/2:ℕ):ℝ) :=
    by exact_mod_cast he
  linarith only [ht]

theorem side_scale : Delete.AtScale n w 108 (1/4) (ribbon (n/2) w) (net (n/2) n w)
    (box (16 * scale n) ∪ cubeWall n) := by
  have hw := h.wide
  have hn := h.short
  refine ⟨net_size _ _ _ (by omega), fun _ hx => cover (by omega) h.half hx, fun x hx y hy => ?_⟩
  rcases Finset.mem_union.mp hy with hi | ho
  · exact h.inner_gap hx hi
  rw [norm_sub_rev]
  refine le_trans ?_ (gap_norm (wall_far (by omega) ho).le (mem_box_norm.mp (ribbon_near hx)))
  have ht : 4 * ((n/2 + 8*w + 1:ℕ):ℝ) + 4 ≤ 3 * (n : ℝ) := by
    exact_mod_cast (show 4 * (n/2 + 8*w + 1) + 4 ≤ 3 * n by omega)
  linarith only [ht]

theorem root_scale (hv : 1 ≤ v) (hv' : 16 * v ≤ w) {c : ℝ}
    (hnw : c * n ≤ 2 * w) : Delete.AtScale n v 108 c (ribbon (n/2) v)
      (net (n/2) n v) (box (16 * scale n) ∪ unionOf (output (n/2) w)) := by
  have hn := h.short
  refine ⟨net_size _ _ _ (by omega), fun _ hx => cover (by omega) (by omega) hx,
    fun x hx y hy => ?_⟩
  refine hnw.trans ?_
  rcases Finset.mem_union.mp hy with hi | ho
  · refine le_trans ?_ (h.inner_gap hx hi)
    have ht : 8 * (w : ℝ) ≤ n := by exact_mod_cast (show 8*w ≤ n by omega)
    linarith only [ht]
  rw [norm_sub_rev]
  refine le_trans ?_ (gap_norm (output_far ho) (mem_box_norm.mp (ribbon_near hx)))
  rw [le_sub_iff_add_le]
  exact_mod_cast (show 2*w + (n/2 + 8*v + 1) ≤ n/2 + 4*w by omega)

theorem outside_core : Disjoint (unionOf (output (n/2) w)) (Delete.core (scale n)) := by
  refine Finset.disjoint_left.mpr fun y hy hv => ?_
  obtain ⟨_, hi⟩ := mem_unionOf.mp hy
  have hw := h.wide
  exact Finset.disjoint_left.mp (slab_outside (by omega : 0 < 4*w)) hi
    (Cut.box_subset (show 16 * scale n - 1 ≤ n/2 by have := h.center; omega) hv)

theorem wall_outside : Disjoint (cubeWall n) (Delete.core (scale n)) :=
  Finset.sdiff_disjoint.mono_right
    (Cut.box_subset (show 16 * scale n - 1 ≤ n-1 by have := h.center; omega))

end Frame

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
