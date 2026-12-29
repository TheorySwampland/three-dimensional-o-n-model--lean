module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Operator
import Mathlib.Tactic.Positivity

/-! # Bounded sections of transfer polynomials -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, FiniteDimensional ℂ (E i)]
  (V : Ultrafilter ι)
  (A : ∀ i, E i →L[ℂ] E i) (hp : ∀ i, (A i).IsPositive) (hn : ∀ i, ‖A i‖ ≤ 1)
  (r : ι → ℝ) (odd : Bool) (κ : ℝ)

/-- The transfer polynomials at the orders prescribed by the clock form a bounded section. -/
def filters : Ultra.operators E :=
  ⟨fun i => Polynomial.aeval (A i) (test odd (order κ (r i))),
    ⟨7 * (mass + 1), fun i => aeval_test_bound (A i) (hp i) (hn i) odd (order κ (r i))⟩⟩

theorem norm_filters :
    ‖Ultra.operator V (filters A hp hn r odd κ)‖ ≤ 7 * (mass + 1) := by
  have hm := mass_pos
  apply Ultra.norm_operator V (by positivity)
  exact .of_forall fun i => aeval_test_bound (A i) (hp i) (hn i) odd (order κ (r i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
