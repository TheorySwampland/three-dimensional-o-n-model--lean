module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Angle.Metric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Phase.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Delay.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Points in the active band stay inside the unit chart. A short chord to either end determines a small angular interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Refined.Stack
open Stack.Portal (place Rigid)
open scoped RealInnerProductSpace

variable {E C β θ a b U u s t ε r χ : ℝ} {g : Chart} {X Y : ℝ → Set ℂ}
    {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {z : ℂ}

theorem Design.lead_size (d : Design a b U u s t) : |lead s a b| ≤ b := by
  unfold lead
  split
  · rw [abs_zero]; exact d.active.le
  rw [abs_of_pos d.active]

theorem Design.trail_size (d : Design a b U u s t) : |trail t a b| ≤ b := by
  unfold trail
  split
  · rw [abs_zero]; exact d.active.le
  rw [abs_neg,abs_of_pos d.active]

theorem Design.sensor (d : Design a b U u s t) : b ∈ Ioc (0:ℝ) (1/10^6) :=
  ⟨d.active,by linarith only [d.thin,d.chord.2]⟩

theorem band_of_active (v : Sites g r) (hb : 0 < b)
    (hz : z ∈ Stack.last g r b U \ Stack.first g r b U) : Phase.inBand g r b z := by
  have ho := active v hb hz
  have hn : z ∉ K g r (-b) := fun h => hz.2 ⟨h,hz.1⟩
  rw [mem_K v.pos v.start,not_lt] at hn
  have hm := (mem_last v.pos v.start).mp hz.1
  rw [max_eq_left ((min_le_left ..).trans (by linarith only [mul_pos hb ho]))] at hm
  rw [Phase.inBand,abs_of_pos ho,abs_le]
  exact ⟨by linarith only [hn],hm.le⟩

theorem Packet.band_near (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
    (hr : r ∈ widths) (hz : Phase.inBand g r b z)
    (hd : ‖physical θ Q r z - place a‖ ≤ 3*a) :
    dist z (marker g s a b r) ≤ 100*a := by
  have v := sites h.move h.wide hr
  have hu (w : ℂ) (hw : Phase.inBand g r b w) : ‖w‖ ≤ 1 := by
    have hl := (abs_le.mp (Phase.radius v h.active hw)).2
    have ht := dist_triangle w (g.center r) 0
    rw [dist_zero_right,dist_zero_right] at ht
    linarith only [ht,hl,v.size.2,h.toDesign.sensor.2,h.wide.small r hr]
  have hp := h.marker_norm hr
  refine (h.backward hr (hu _ hz) hp).trans ?_
  rw [show physical θ Q r (marker g s a b r) = place a from h.view.point r hr]
  linarith only [hd,h.chord.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
