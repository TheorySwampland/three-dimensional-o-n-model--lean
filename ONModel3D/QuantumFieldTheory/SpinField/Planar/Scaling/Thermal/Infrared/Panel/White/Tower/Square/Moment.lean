module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Center

/-! Integrate the full-state even loss at arbitrary order. The spatial
exponent is strictly above two, so the advertised square rate holds
also when the two boxes coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Ramp.Budget.Trial.Relay.Angle (evenLoss)

theorem square_moment (ht : Current.BoundedTwist) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d →
      (∫ σ, evenLoss b (XY.freeState b) (move o (box d)) (move o (box l)) σ ^ p
        ∂(XY.freeState b).toMeasure) ≤ (C * (((l:ℝ)/d)^2))^p := by
  obtain ⟨δ,K,hδ,hδ',hK,hf⟩ := square_first ht
  have hd := zero_lt_two.trans hδ
  obtain ⟨C,hC,h⟩ := center ht hK hd hδ' p hp
  refine ⟨C,hC,fun b o l d hl hld => ?_⟩
  have hs := Scale.weaken (Scale.decay_scale hd hδ') hK
  refine (h hs (local_square b) hl hld (hf b l d hl) o).trans ?_
  have hr : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hr' : 0 < (d:ℝ) := Nat.cast_pos.mpr (hl.trans hld)
  have hC' := zero_lt_one.trans_le hC
  refine pow_le_pow_left₀ (mul_nonneg hC'.le
    (div_pos (hs.positive d (hl.trans hld)) (hs.positive l hl)).le) ?_ p
  refine mul_le_mul_of_nonneg_left ?_ hC'.le
  rw [Scale.decay_ratio hl (hl.trans hld), Real.rpow_neg (by positivity), ← Real.inv_rpow
    (by positivity), inv_div, ← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge (div_pos hr hr')
    ((div_le_one hr').mpr (Nat.cast_le.mpr hld)) hδ.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
