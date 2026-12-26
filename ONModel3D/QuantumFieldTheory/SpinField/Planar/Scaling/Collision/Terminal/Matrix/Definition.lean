module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Euler transfer of two coefficients. The negative eigenvector is
oriented so that its second coordinate is positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix

open Filter

def step (x y h : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 + h * x * v.2, v.2 + h * y * v.1)

def euler (x y T : ℝ) (v : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  (step x y (T / n))^[n] v

/-- The limit of the finite transfers, evaluated below for nonnegative rates. -/
def flow (x y T : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  limUnder atTop (euler x y T v)

def slope (x y : ℝ) : ℝ := √(x * y) / x

def plusCoeff (r : ℝ) (v : ℝ × ℝ) : ℝ := (v.1 + v.2 / r) / 2

def minusCoeff (r : ℝ) (v : ℝ × ℝ) : ℝ := (v.2 / r - v.1) / 2

def modes (r a b : ℝ) : ℝ × ℝ :=
  a • ((1,r) : ℝ × ℝ) + b • ((-1,r) : ℝ × ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Matrix
end
