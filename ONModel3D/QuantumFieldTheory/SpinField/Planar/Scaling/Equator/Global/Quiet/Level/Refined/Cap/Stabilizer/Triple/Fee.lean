module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Fixed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! An algebraic calculation of the scale factor for three consecutive inversions. X, Y and Z are the squared distances to their poles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Triple

variable {R T X Y Z L P f g h a : ℝ}

theorem fee (hL : T < L) (ha : a * (L - T) = R)
    (hf : f*X = R) (hg : g*Y = T) (hh : h*Z = R)
    (hy : Y = f^2*X - f*P + L) (hz : Z = g^2*Y + g*(f*P-2*L) + L) :
    h*(1-g) = a*(1-h*g*f) ∧
      h*g*f*(X - a*P + a^2*L) = (a^2*T) := by
  have hy' : Y = f*R - f*P + L := by
    linear_combination hy + f * hf
  have hz' : Z = g*f*R + (1-g)*(L-T) := by
    linear_combination hz + (g-1) * hg + g * hy'
  have h₁ : h*(1-g) = a*(1-h*g*f) := by
    apply mul_right_cancel₀ (sub_pos.mpr hL).ne'
    linear_combination hh - h * hz' - (1-h*g*f) * ha
  have h₂ : f*(X - a*P + a^2*L) = a*(Y-T) + a^2*f*T := by
    linear_combination hf - a * hy' + (a*f-1) * ha
  refine ⟨h₁,?_⟩
  linear_combination h*g * h₂ + h*a * hg + a*T * h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Triple
end
