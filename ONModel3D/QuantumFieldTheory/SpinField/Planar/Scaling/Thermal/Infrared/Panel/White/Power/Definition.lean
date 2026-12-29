module

public import Mathlib.Basic.Real.Basic

/-! # Common-scale exponents for a finite record

Q and D have a single increment error on the unit interval. The
stopping rule uses the first grid value reaching the prescribed level.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power

/-- The three increment bounds use the same rounding allowance. -/
structure Profile (α e : ℝ) (Q D : ℝ → ℝ) : Prop where
  q0 : Q 0 = 0
  d0 : D 0 = 0
  qLower : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
    (1+α)*(y-x)-e ≤ Q y-Q x
  dLower : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
    Q y-Q x+α*(y-x)-e ≤ D y-D x
  dUpper : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
    D y-D x ≤ (3/2-α)*(y-x)+e

def P (Q D : ℝ → ℝ) (x : ℝ) := 2*D x - Q x

def k (Q D : ℝ → ℝ) (ε x : ℝ) := P Q D x - ε*x

def d (D : ℝ → ℝ) (ε : ℝ) := D 1 + ε

def x (J j : ℕ) : ℝ := (j : ℝ)/J

def η (α : ℝ) := α^2/128

/-- Stopping level, increment estimates, and the three losses on the
entire prefix including its last grid point. -/
structure Stop (α e ε : ℝ) (Q D : ℝ → ℝ) (J f : ℕ) : Prop where
  pos : 1 ≤ f
  le : f ≤ J
  hit : d D ε + ε ≤ k Q D ε (x J f)
  first : ∀ j < f, k Q D ε (x J j) < d D ε + ε
  room : x J f ≤ 1 - α/4
  dlt : d D ε < 3/2
  gain : ∀ j < f, 0 < k Q D ε (x J (j+1)) - k Q D ε (x J j) ∧
    k Q D ε (x J (j+1)) - k Q D ε (x J j) ≤ 2*(J : ℝ)⁻¹ + 4*e
  dom : ∀ j ≤ f, Q (x J j) ≤ k Q D ε (x J j)
  gap : ∀ j ≤ f,
    d D ε - 3 + 3*x J j - Q (x J j) < -8*η α ∧
    2*d D ε - 3 + 3*x J j - Q (x J j) - k Q D ε (x J j) < -8*η α ∧
    2*d D ε - 3 + 3*x J j - 2*k Q D ε (x J j) < -8*η α

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power
end
