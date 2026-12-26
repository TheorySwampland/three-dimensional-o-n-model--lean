module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Visit

/-! A supersolution for the bridge recurrence with a cost at every
arrival at a fixed vertex, including repeated visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

open NonGaussian Bridge

/-- The estimate is required on every table of residual squared radii.
At the initial table the cost is controlled by a single double mark. -/
structure Barrier {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) (b : I) (C : ℝ) where
  V : I → I → (I → ℝ) → ℝ
  continuous : ∀ x a, Continuous (V x a)
  nonneg : ∀ x a q, 0 ≤ q → q ≤ 1 → 0 ≤ V x a q
  step : ∀ x a q, 0 ≤ q → q ≤ 1 →
    (if a = x then source g q a b else 0) +
      (∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, V x j (Function.update q a t)) ≤ V x a q
  top : ∀ x a, V x a 1 ≤ C * pairSource g 1 a b x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
end
