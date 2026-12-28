module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Delete

/-! # Even and odd comparisons for a relative rotation of two prescribed angle tables -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open StatisticalMechanics LayerBridge.Twist

variable {V : Type} [Fintype V] [DecidableEq V]

def even (S T : Finset V) (W : (V → Circle) → ℝ) (a b : V → Circle) :=
  (joint S T W a b + joint S T W a (fun i => -(b i))) / 2

structure Orbit (S T : Finset V) (W : (V → Circle) → ℝ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  odd : ∀ a b, |joint S T W a b - joint S T W a (fun i => -(b i))| ≤
    2 * δ * even S T W a b
  rotate : ∀ a b (z : Circle), even S T W a (fun i => z * b i) ≤
    Real.exp (δ^2) * even S T W a b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
