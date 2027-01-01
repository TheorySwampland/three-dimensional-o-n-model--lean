module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Distant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The reflected chart is open and has uniformly bounded distortion. Both systems measure distances from the center of the target disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric
open Corner (circle flip)
open EuclideanGeometry (inversion)
open Refined.Congruence (Coordinate Ruler Pencil OpenChart)
open Refined.Cell (envelope)
open scoped Topology

variable {p w x y z : ℂ} {r t b u s : ℝ}

theorem offset (hu : u ∈ Ioo (1:ℝ) 2) (hw : ‖w‖ ≤ 3/2)
    (hz : z ∈ envelope u) : dist z w ≤ 57/10 := by
  rw [dist_eq_norm]
  linarith only [norm_sub_le z w,chart hu hz,hw]

theorem direct (hu : u ∈ Ioo (1:ℝ) 2) (hw : ‖w‖ ≤ 3/2) :
    Coordinate (envelope u) (shift w) := by
  refine ⟨fun z hz => ?_,fun z _ v _ => ?_,fun z _ v _ => ?_⟩
  · rw [shift,← dist_eq_norm]
    exact (offset hu hw hz).trans (by norm_num)
  all_goals rw [shifted]; exact le_mul_of_one_le_left dist_nonneg (by norm_num)

namespace Distant

variable (h : Distant p w r b)
include h

theorem coord (hu : u ∈ Ioo (1:ℝ) 2) :
    Coordinate (envelope u) (shift w ∘ circle p r) := by
  have hh {z : ℂ} (hz : z ∈ envelope u) := offset hu h.room hz
  have hn {z : ℂ} (hz : z ∈ envelope u) : dist z w ≤ 6 := (hh hz).trans (by norm_num)
  constructor
  · intro z hz
    rw [Function.comp_apply,shift,← dist_eq_norm]
    have ht := (h.distortion (hn hz) (x := z) (y := w) (by simp)).1
    linarith only [ht,hh hz,h.displacement,dist_triangle (circle p r z) (circle p r w) w]
  · intro x hx y hy
    rw [Function.comp_apply,Function.comp_apply,shifted]
    exact (h.distortion (hn hx) (hn hy)).1.trans
      (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)
  intro x hx y hy
  rw [Function.comp_apply,Function.comp_apply,shifted]
  exact (h.distortion (hn hx) (hn hy)).2.trans
    (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)

theorem continuous (hx : ‖x‖ ≤ 6) : ContinuousAt (circle p r) x := by
  have he : x - p ≠ 0 := sub_ne_zero.mpr (by
    intro hxp
    rw [hxp] at hx
    linarith only [h.pole,hx])
  rw [inverse]
  exact continuousAt_const.inversion continuousAt_const continuousAt_id (sub_ne_zero.mp he)

theorem opened {A : Set ℂ} (hs : A ⊆ ball 0 4) (ho : IsOpen A) :
    IsOpen (circle p r '' A) := by
  have hv : Function.Involutive (circle p r) := Disk.circle_twice p h.pos
  rw [hv.image_eq_preimage_symm,isOpen_iff_mem_nhds]
  intro z hz
  have hn : z-p ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl
    have he := mem_ball_zero_iff.mp (hs hz)
    rw [circle,sub_self,Corner.flip_zero,smul_zero,add_zero] at he
    linarith only [he,h.pole])
  have hc : ContinuousAt (circle p r) z := by
    rw [inverse]
    exact continuousAt_const.inversion continuousAt_const continuousAt_id (sub_ne_zero.mp hn)
  exact hc.preimage_mem_nhds (ho.mem_nhds hz)

theorem charted : OpenChart (circle p r) := by
  have hv : Function.Involutive (circle p r) := Disk.circle_twice p h.pos
  refine ⟨hv.injective.injOn,fun _ => h.opened,?_⟩
  intro A hs
  refine (image_closure_of_isCompact (isBounded_ball.subset hs).isCompact_closure ?_).symm
  intro z hz
  have hh := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall (closure_mono hs hz))
  exact (h.continuous (hh.trans (by norm_num))).continuousWithinAt

end Distant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
