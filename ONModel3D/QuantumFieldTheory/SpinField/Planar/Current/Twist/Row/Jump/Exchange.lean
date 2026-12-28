module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result
import Mathlib.Tactic.Abel

/-! Difference-charge exchange against an extra dipole, with the
original two far labels and all remaining radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Scaling.Thermal.Length.Arrival (four)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) (q : I → ℝ) (y v i j w : I)

local macro "balance" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_one,ofMul_inv]
             abel))

theorem exchange :
    four G y v i j q * response G q v w ≤
      four G y v i w q * response G q v j +
      four G y v j w q * response G q v i := by
  let p := evaluation y * evaluation v / (evaluation i * evaluation j)
  let r := evaluation v / evaluation w
  have h := fourier_switch G (G.weaken_nonneg q) p r w y j i (by unfold p r; balance)
  have h₁ : p * evaluation j / evaluation w =
      evaluation y * evaluation v / (evaluation i * evaluation w) := by unfold p; balance
  have h₂ : p * evaluation i / evaluation w =
      evaluation y * evaluation v / (evaluation j * evaluation w) := by unfold p; balance
  have h₃ (z : I) : r * evaluation w / evaluation z = evaluation v / evaluation z := by
    unfold r
    balance
  rw [h₁,h₂,h₃,h₃] at h
  unfold p r at h
  simp only [four_formula,response]
  have hx := mul_le_mul_of_nonneg_left h (show 0 ≤ Real.sqrt (q y) * Real.sqrt (q v) *
    Real.sqrt (q i) * Real.sqrt (q j) * Real.sqrt (q v) * Real.sqrt (q w) by positivity)
  linarith only [hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
