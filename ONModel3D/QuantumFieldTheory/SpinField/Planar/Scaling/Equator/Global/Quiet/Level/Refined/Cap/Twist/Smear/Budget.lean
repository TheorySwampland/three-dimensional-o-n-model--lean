module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Density
import Mathlib.Tactic.Linarith

/-! One budget applies to all three translates of the strip kernel,
including their restrictions to an arbitrary modular time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}

def height : ℂ := ((π/2:ℝ):ℂ)*I

def mass (n : ℕ) (z : ℂ) := ∫ t, density n z t

def budget (n : ℕ) (z : ℂ) := 1 + mass n z + mass n (z+height) + mass n (z-height)

theorem mass_nonneg (n : ℕ) (z : ℂ) : 0 ≤ mass n z :=
  integral_nonneg (nonnegative n z)

theorem budget_one (n : ℕ) (z : ℂ) : 1 ≤ budget n z := by
  unfold budget
  linarith only [mass_nonneg n z,mass_nonneg n (z+height),mass_nonneg n (z-height)]

theorem mass_le (n : ℕ) (hw : w = z ∨ w = z+height ∨ w = z-height) :
    mass n w ≤ budget n z := by
  unfold budget
  rcases hw with h|h|h <;> rw [h] <;>
    linarith only [mass_nonneg n z,mass_nonneg n (z+height),mass_nonneg n (z-height)]

theorem limit (n : ℕ) (hw : w = z ∨ w = z+height ∨ w = z-height) (D : Set ℝ) :
    (∫ t in D, ‖weight n w t‖) ≤ budget n z := by
  refine (setIntegral_le_integral (integrable_weight n w).norm
    (.of_forall fun t => norm_nonneg _)).trans ?_
  exact (integral_mono (integrable_weight n w).norm (integrable_density n w)
    (bound n w)).trans (mass_le n hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
