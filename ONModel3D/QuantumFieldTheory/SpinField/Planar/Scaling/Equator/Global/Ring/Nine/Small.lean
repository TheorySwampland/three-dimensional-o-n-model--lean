module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Tail
import Mathlib.Tactic.Linarith

/-! The microscopic bound for a central rectangle only requires a common upper scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot Arm.Slot.Step Arm.Slot.Step.Jump

theorem small {S : Finset Sweep.Site → ℝ} {b D w h : ℝ} {C X : Set ℂ}
    (hs : StripEntropy S b) (hd : 0 < D) (hw : w ≤ D) (hh : h ≤ D)
    (hc : Sweep.Window C) (hx : Sweep.Window X) :
    Arm.Buffer.price S (Grid.center w h) C X ≤ 8 * |b| * D^2 := by
  have hi : Grid.center w h ⊆ strip D (-D) D := by
    rintro z ⟨hr,hi⟩
    exact ⟨by linarith,abs_lt.mp (show |z.re| < D by linarith)⟩
  have ha : volume.real (Grid.center w h) ≤ 4*D^2 := by
    refine (measureReal_mono hi (window_strip ..).bounded.measure_lt_top.ne).trans ?_
    rw [strip_area hd.le (by linarith)]
    exact le_of_eq (by ring)
  have he := Grid.window_center w h
  have h₁ := (abs_le.mp (increment hs.site he hc)).2
  have h₂ := (abs_le.mp (increment hs.site he hx)).2
  unfold Arm.Buffer.price
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right ha (abs_nonneg b),
    mul_le_mul_of_nonneg_left (le_abs_self b) (measureReal_nonneg
      (μ := volume) (s := Grid.center w h))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring
end
