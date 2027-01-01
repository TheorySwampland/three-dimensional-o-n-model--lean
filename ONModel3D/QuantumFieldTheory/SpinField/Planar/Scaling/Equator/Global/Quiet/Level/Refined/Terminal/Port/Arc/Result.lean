module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Arc.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual latitude sweep is an outer plan with the same four-circle
support and the prescribed endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Metric Set Real Filter
open Latitude (belt widths)
open Loop.Ratio (radius)
open Bow.Fan (unit unit_norm)
open Physical (thickness)
open scoped Topology

variable {θ r s t u w κ : ℝ} {z : ℂ}

theorem actual_opened (ht : θ ∈ belt) (hr : r ∈ widths) (hw : w ∈ tiny) (s : ℝ) :
    Opened θ θ (s+w/2) (w/2) r w := by
  have hκ := ratio_mem (z := (θ,r)) ⟨ht,hr⟩
  have hp := Arc.range hκ
  have hh : w^3 ≤ 1/10 := (pow_le_pow_left₀ hw.1.le hw.2 3).trans (by norm_num)
  have hd : w^3 ≤ dist (unit s) (unit (s+w)) := by
    simpa only [one_smul] using gap hw (by linarith only [hw.2] : w/100 ≤ 1) s
  rw [Opened,add_sub_cancel_right,show s+w/2+w/2=s+w by ring]
  refine ⟨?_,?_,?_,?_⟩
  · rw [Bow.join,Arc.cap ht hr,Arc.cap ht hr]
    exact isOpen_ball.union isOpen_ball
  · rw [Arc.upper ht hr]
    exact (Physical.arc_nested ..).opened hκ
  · have hv (u : ℝ) : ‖unit u‖ ∈ Icc (w^3) 1 := by
      rw [unit_norm]
      exact ⟨hh.trans (by norm_num),le_rfl⟩
    refine support (c := 1-thickness (radius (θ,r))) (m := 1+thickness (radius (θ,r)))
      (b := thickness (radius (θ,r))) hw (hv s) (hv _) hd
      ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
      ⟨by linarith only [hp.2],by linarith only [hp.1]⟩
      ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
      (.inr (by linarith only [hh,hp.1])) (union_subset ?_ (Arc.rim ht hr _ _))
    rw [Bow.join,Arc.cap ht hr,Arc.cap ht hr]
    exact (frontier_union_subset ..).trans ((union_subset_union
      (inter_subset_left.trans frontier_ball_subset_sphere)
      (inter_subset_right.trans frontier_ball_subset_sphere)).trans subset_union_left)
  rw [Arc.upper ht hr]
  exact (Refined.Cell.arc_inside ..).trans sdiff_subset

theorem actual (ht : θ ∈ belt) (hw : w ∈ tiny) (s : ℝ) :
    Plan θ w (fun r => Bow.join (θ,r) θ s (s+w))
      (fun r => Reading.roll s (Physical.arc 0 w (radius (θ,r)))) := by
  have h := outer ht hw ⟨(half_pos hw.1).le,half_le_self hw.1.le⟩
    (Latitude.sin_pos_belt ht).le (visible_belt ht)
    (fun _ hr => actual_opened ht hr hw s)
  rw [add_sub_cancel_right,show s+w/2+w/2=s+w by ring] at h
  obtain ⟨⟨d,c,a,u,e,hd,hv,hm⟩,hl⟩ := h
  refine ⟨⟨d,c,a,u,e,hd,hv,fun r hr => ?_⟩,fun r hr t ht' hq => ?_⟩
  · rw [← Arc.region ht hr]
    exact hm r hr
  rw [← Arc.region ht hr]
  exact hl r hr t ht' hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
