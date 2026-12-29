module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Window
import Mathlib.Tactic.Linarith

/-! Freeze each row at the outer radius. Both the first-moment estimate
and the charge scale have a common constant on this row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian.Qualification (amplitude)
open Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Spatial (Scale)

theorem deficit_first (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (b : Length.Band) (r R : ℕ), 1 ≤ r → r ≤ R →
      (8:ℝ)*R*m b ≤ 1 →
        Scale (Scale.charge b R) (3/2) K ∧
        First b (Deficit.loss b) (Scale.charge b R) K r R := by
  obtain ⟨B,H,hB,hH,hw⟩ := Wired.rates ht
  obtain ⟨C,hC,hf⟩ := Deficit.first ht hB hH hw
  obtain ⟨_,A,_,_,_,h⟩ := Power.rows_of_current ht
  refine ⟨max A C,hC.trans (le_max_right ..),?_⟩
  intro b r R hr hd hm
  have row := h b b.property R (by linarith only [hm])
  refine ⟨Scale.weaken (Scale.charge_scale row (hr.trans hd)) (le_max_left ..),?_⟩
  intro n o x hn hn' hx
  have hnm := Length.window_mono (Length.in_band b.property) hn'
    (show (R:ℝ)*m b ≤ 1/8 by linarith only [hm])
  simpa only [Scale.charge,min_eq_left hn',min_eq_left hd,mul_div_assoc] using
    (hf b r n o x hr hn hx (by linarith only [hnm])).trans
      (mul_le_mul_of_nonneg_right (le_max_right A C)
        (div_pos (row.free.amplitude_pos n) (row.free.amplitude_pos r)).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
