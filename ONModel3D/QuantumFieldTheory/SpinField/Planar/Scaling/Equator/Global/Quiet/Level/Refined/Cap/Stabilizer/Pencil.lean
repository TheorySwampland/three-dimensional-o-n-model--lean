module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Mobius.Rule
import Mathlib.Tactic.Linarith

/-! The shifted and reflected distance pencils satisfy the same separation tests on every admissible survey. -/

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

open Refined.Section (Axis axis_norm)
open Refined.Congruence.Mobius (axis_gap)

def axes (w : ℂ) : Pencil := fun c t => (w+c,t)

def reflected (p w : ℂ) (r : ℝ) : Pencil :=
  fun c t => (center p r (w+c) t,size p r (w+c) t)

theorem offset_mem (w c z : ℂ) (t : ℝ) :
    shift w z ∈ ball c t ↔ z ∈ ball (w+c) t := by
  rw [shift,mem_ball,mem_ball,dist_eq_norm,dist_eq_norm,sub_sub]

theorem ruler (hu : u ∈ Ioo (1:ℝ) 2) (hw : ‖w‖ ≤ 3/2) :
    Ruler (envelope u) (shift w) (axes w) := by
  refine ⟨direct hu hw,?_,?_,?_,?_,?_⟩
  · intro c _ t _
    ext z
    exact and_congr_right fun _ => offset_mem w c z t
  · intro c hc t ht
    refine ⟨?_,ht.2.trans (by norm_num)⟩
    change ‖w+c‖ ≤ 24
    linarith only [norm_add_le w c,axis_norm hc,hw]
  · intro c _ t ht
    change t ≤ 2*t
    linarith only [ht.1]
  · intro c hc d hd hne t _ s _
    rw [Prod.dist_eq]
    apply le_max_of_le_left
    change 1 ≤ dist (w+c) (w+d)
    rw [dist_add_left]
    linarith only [axis_gap hc hd hne]
  intro c _ t _ s _
  rw [Prod.dist_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) zero_le_two)
  change |t-s| ≤ 2*dist t s
  rw [Real.dist_eq]
  exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)

theorem Distant.ruler (h : Distant p w r b) (hu : u ∈ Ioo (1:ℝ) 2) :
    Ruler (envelope u) (shift w ∘ circle p r) (reflected p w r) := by
  have hn {c : ℂ} (hc : Axis c) : dist (w+c) w ≤ 6 := by
    rw [dist_eq_norm,add_sub_cancel_left]
    exact axis_norm hc
  refine ⟨h.coord hu,?_,?_,?_,?_,?_⟩
  · intro c hc t ht
    ext z
    exact and_congr_right fun _ => (offset_mem w c (circle p r z) t).trans
      (pull h.pos ht.1 (ht.2.trans_lt (h.remote (hn hc))) z)
  · intro c hc t ht
    refine ⟨?_,(h.size_bound (hn hc) ht).2⟩
    change ‖center p r (w+c) t‖ ≤ 24
    rw [← dist_zero_right]
    have ha := (h.distortion (hn hc) (y := w) (by simp)).1
    linarith only [h.center_close (hn hc) ht,ha,hn hc,h.displacement,h.room,
      dist_triangle (center p r (w+c) t) (circle p r (w+c)) 0,
      dist_triangle (circle p r (w+c)) (circle p r w) 0,
      dist_triangle (circle p r w) w 0,dist_zero_right w]
  · intro c hc t ht
    exact (h.size_bound (hn hc) ht).1
  · intro c hc d hd hne t ht s hs
    rw [Prod.dist_eq]
    apply le_max_of_le_left
    change 1 ≤ dist (center p r (w+c) t) (center p r (w+d) s)
    have hx := (h.distortion (hn hc) (hn hd)).2
    rw [dist_add_left] at hx
    have hh := h.center_close (hn hc) ht
    rw [dist_comm] at hh
    linarith only [axis_gap hc hd hne,hx,hh,h.center_close (hn hd) hs,
      dist_triangle (circle p r (w+c)) (center p r (w+c) t) (circle p r (w+d)),
      dist_triangle (center p r (w+c) t) (center p r (w+d) s) (circle p r (w+d))]
  intro c hc t ht s hs
  rw [Prod.dist_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) zero_le_two)
  change |t-s| ≤ 2*dist (size p r (w+c) t) (size p r (w+c) s)
  rcases le_total t s with hl|hl
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl),dist_comm,Real.dist_eq]
    exact (h.spread (hn hc) ht hs hl).trans (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
  rw [abs_of_nonneg (sub_nonneg.mpr hl),Real.dist_eq]
  exact (h.spread (hn hc) hs ht hl).trans (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
