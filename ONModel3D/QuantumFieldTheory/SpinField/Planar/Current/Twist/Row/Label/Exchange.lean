module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result
import Mathlib.Tactic.Abel

/-! An auxiliary dipole with one endpoint at the marked site leaves
the weak terminal in a single factor. Both copies carry their
actual radii, even at coincident sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Scaling.Thermal.Length.Arrival (four)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) (q : I → ℝ) (y v i u w : I)

def six (y v i u w : I) :=
  Sector.residual G q ((Pi.single v 1 + Pi.single y 1) + Pi.single w 1)
    ((Pi.single i 1 + Pi.single i 1) + Pi.single u 1)

theorem six_nonneg : 0 ≤ six G q y v i u w :=
  Sector.residual_nonneg ..

private theorem six_formula :
    six G q y v i u w = Real.sqrt (q y) * Real.sqrt (q v) * Real.sqrt (q w) *
      Real.sqrt (q i)^2 * Real.sqrt (q u) * fourier G.charge (G.weaken q)
        (evaluation y * evaluation v * evaluation w / (evaluation i ^ 2 * evaluation u)) := by
  simp only [six, Sector.residual_eq, Sector.ratePower_add, Current.ratePower_single,
    Function.comp_apply, Current.monomial_mul, Current.monomial_single, pow_one, sq,
    mul_comm (evaluation v) (evaluation y)]
  ring

local macro "balance" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_one, ofMul_inv]
             abel))

theorem exchange :
    six G q y v i u w * response G q v i ≤
      four G y v i u q * four G v w i i q +
      four G y v i i q * four G v w i u q := by
  let p := evaluation y * evaluation v * evaluation w / (evaluation i ^ 2 * evaluation u)
  let r := evaluation v / evaluation i
  have h := fourier_switch G (G.weaken_nonneg q) p r w y i u (by unfold p r; balance)
  have h₁ : p * evaluation i / evaluation w =
      evaluation y * evaluation v / (evaluation i * evaluation u) := by unfold p; balance
  have h₂ : p * evaluation u / evaluation w =
      evaluation y * evaluation v / (evaluation i * evaluation i) := by unfold p; balance
  have h₃ (a : I) : r * evaluation w / evaluation a =
      evaluation v * evaluation w / (evaluation i * evaluation a) := by unfold r; balance
  rw [h₁, h₂, h₃, h₃] at h
  unfold p r at h
  simp only [six_formula, Jump.four_formula, response]
  have hx := mul_le_mul_of_nonneg_left h (show 0 ≤ Real.sqrt (q y) * Real.sqrt (q v)^2 *
    Real.sqrt (q w) * Real.sqrt (q i)^3 * Real.sqrt (q u) by positivity)
  linarith only [hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
end
