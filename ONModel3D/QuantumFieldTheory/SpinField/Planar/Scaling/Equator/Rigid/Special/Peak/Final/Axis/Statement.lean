module

public import QFTInfra.Foundation.Spacetime
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! A bounded kernel and a compactly supported response with two successive derivatives on each axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis

open QFTInfra.Foundation (Point)
open MeasureTheory Set

def direction (n : Fin 6) : Fin 3 := ⟨n.val/2,by omega⟩

def line (x : Point 2) (i : Fin 3) (t : ℝ) := x + t • Pi.single i (1:ℝ)

def ramp (x z : Point 2) := ∏ i : Fin 3, max (x i - z i) 0

structure Kernel (K : Point 2 → Point 2 → ℝ) : Prop where
  continuous : Continuous (Function.uncurry K)
  support : ∀ x w, 1 < ‖x‖ → K x w = 0
  bound : ∃ M : ℝ, ∀ x w, |K x w| ≤ M

structure Response (μ : Measure (Point 2)) (D : Fin 7 → Point 2 → Point 2 → ℝ) : Prop where
  measurable : ∀ n, Measurable (Function.uncurry (D n))
  support : ∀ n x w, 1 < ‖x‖ → D n x w = 0
  continuous : ∀ n w, Continuous (fun x => D n x w)
  bound : ∃ β : Point 2 → ℝ, Integrable β μ ∧ ∀ n x w, |D n x w| ≤ β w
  step : ∀ (n : Fin 6) (x w : Point 2), HasDerivAt
    (fun t => D n.castSucc (line x (direction n) t) w) (D n.succ x w) 0

def Estimate (μ : Measure (Point 2)) (D : Fin 7 → Point 2 → Point 2 → ℝ)
    (K : Point 2 → Point 2 → ℝ) (A : ℝ) :=
  ∀ z : Point 2, ‖z‖ ≤ 1 →
    |∫ w, D 6 z w * (∫ x, ramp x z * K x w) ∂μ| ≤ A

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis
end
