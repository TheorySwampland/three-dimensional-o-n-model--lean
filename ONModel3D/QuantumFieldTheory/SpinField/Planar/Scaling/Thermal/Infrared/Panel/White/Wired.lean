module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Iterate
import Mathlib.Tactic.Positivity

/-! First and second harmonics for a single actual free state throughout
a finite annulus. The temperature is chosen after the constants. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open Thermal.Length

theorem rates (ht : Current.BoundedTwist) :
    ∃ K H : ℝ, 1 ≤ K ∧ 0 < H ∧ Rate K H := by
  obtain ⟨B,hB,hf⟩ := first ht
  obtain ⟨K,hK,hp⟩ := port ht
  obtain ⟨A,hA,ha⟩ := averaged ht
  obtain ⟨H,hH,h₂⟩ := second ht hA ha hK hp
  obtain ⟨α,C,_,_,_,hr⟩ := Power.rows_of_current ht
  refine ⟨max 1 (4*B*C),H,le_max_left ..,hH,?_⟩
  intro β o s d hs hd hw μ
  refine ⟨?_,h₂ β o s d hs hd hw μ⟩
  have h := hr β β.property d hw
  obtain ⟨N,hN,he⟩ := ((eventually_ge_atTop (d+1)).and (hf β s d hs hd hw)).exists
  refine (mul_le_mul_of_nonneg_left ((first_le β μ hd hN o).trans he)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ratio h hs hd) hB.le) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (leg_pos β d).le) (leg_pos β s).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
end
