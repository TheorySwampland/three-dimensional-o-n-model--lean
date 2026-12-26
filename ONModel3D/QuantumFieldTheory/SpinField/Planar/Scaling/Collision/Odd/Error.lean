module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Ready

/-! The same scalar error controls the single leg and the three-leg
comparison. It grows at a rate independent of the number of shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

def error (C h : ℝ) : ℕ → ℝ
  | 0 => h
  | k+1 => (1 + 2097152*h) * error C h k + C * h^2

def remainder (d : ℕ) (T M : ℝ) := price d T * (M^2 + 32)

def finalError (C R P h : ℝ) (k : ℕ) :=
  513 * error C h k + 512 * R * (1-h)^k + 3 * P * h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
end
