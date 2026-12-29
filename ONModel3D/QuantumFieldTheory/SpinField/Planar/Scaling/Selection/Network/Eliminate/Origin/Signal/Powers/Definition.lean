module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube
public import Mathlib.Data.Fintype.Sigma

/-! Coefficients for all ordered coordinate monomials through a
fixed degree in a finite magnetic record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Filter MeasureTheory Stress.Fixed
open scoped Topology

abbrev Index (m d : ℕ) := Σ n : Fin (d + 1), Fin n.val → Fin m

/-- The empty index gives the constant monomial. -/
def monomial {m d : ℕ} (b : Index m d) (y : Fin m → ℝ) : ℝ :=
  ∏ j, y (b.2 j)

/-- The signed polynomial pairing is bounded by its actual square
norm plus a vanishing coefficient cost at each fixed degree. -/
def MomentBound {m : ℕ} (ν : ProbabilityMeasure (SpinConfiguration 2))
    (P : ℕ → Observable) (Y : ℕ → SpinConfiguration 2 → (Fin m → ℝ)) (B : ℝ) : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in atTop, ∀ a : Index m d → ℝ,
    |∫ σ, P i σ * (∑ j, a j * monomial j (Y i σ)) ∂ν.toMeasure| ≤
      B * Cube.l2 ν.toMeasure (fun σ => ∑ j, a j * monomial j (Y i σ)) + ε * ‖a‖

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
end
