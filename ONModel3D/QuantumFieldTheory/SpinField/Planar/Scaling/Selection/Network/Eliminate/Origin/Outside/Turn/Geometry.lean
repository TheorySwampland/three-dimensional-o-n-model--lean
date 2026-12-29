module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Side
import Mathlib.Tactic.FinCases

/-! Move the face at third coordinate `h` to the zero-time plane
and turn its outer half-space in the opposite direction. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open StatisticalMechanics
open Stiffness.Markov (level lower upper mirror)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

def turn (h : ℕ) : Site ≃ Site where
  toFun y := ![(h : ℤ)-y 2,y 1,y 0]
  invFun y := ![y 2,y 1,(h : ℤ)-y 0]
  left_inv y := by
    funext i
    fin_cases i <;> simp
  right_inv y := by
    funext i
    fin_cases i <;> simp

theorem turn_apply (h : ℕ) (y : Site) : turn h y = ![(h : ℤ)-y 2,y 1,y 0] := rfl

theorem turn_symm_apply (h : ℕ) (y : Site) : (turn h).symm y = ![y 2,y 1,(h : ℤ)-y 0] := rfl

theorem turn_level (h : ℕ) (y : Site) : turn h y ∈ level 0 0 ↔ y ∈ level 2 (h : ℤ) := by
  change (h : ℤ)-y 2 = 0 ↔ y 2 = h
  omega

theorem turn_lower (h : ℕ) (y : Site) : turn h y ∈ lower 0 0 ↔ y ∈ upper 2 (h : ℤ) := by
  change (h : ℤ)-y 2 ≤ 0 ↔ (h : ℤ) ≤ y 2
  omega

theorem turn_upper (h : ℕ) (y : Site) : turn h y ∈ upper 0 0 ↔ y ∈ lower 2 (h : ℤ) := by
  change 0 ≤ (h : ℤ)-y 2 ↔ y 2 ≤ h
  omega

theorem turn_mirror (h : ℕ) (y : Site) :
    mirror 0 0 (turn h y) = turn h (mirror 2 (h : ℤ) y) := by
  funext i
  change axisReflection 0 (2*0) (turn h y) i = turn h (axisReflection 2 (2*h) y) i
  fin_cases i <;> simp [turn_apply,axisReflection]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
