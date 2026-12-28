module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Passage
import Mathlib.Tactic.Positivity

/-! The component normalization at each fixed dyadic multiple of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint

open Critical

def unit (z : Spacing) (Δ : ℝ) (n : ℕ) : Spacing :=
  ⟨Real.sqrt 2 * z.val * ((256 : ℝ) ^ n) ^ Δ, by
    change 0 < Real.sqrt 2 * z.val * ((256 : ℝ) ^ n) ^ Δ
    have hz : 0 < z.val := z.property
    positivity⟩

theorem unit_val (z : Spacing) (Δ : ℝ) (n : ℕ) :
    (unit z Δ n).val = Real.sqrt 2 * z.val * ((256 : ℝ) ^ n) ^ Δ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint
end
