module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Weak.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Embedding

/-! # The whole-plane operator section given by the row limits -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open MeasureTheory Filter
open Equator.Plane.Bridge (Config)

variable (ν : ProbabilityMeasure Config) (W : Ultrafilter (ℕ × ℕ))
  (X : Ultra.operators Wave.Layer)

/-- The genuine reading in each row is the weak limit on the whole plane. -/
def genuine : Ultra.operators (Plane.family ν) :=
  ⟨fun i => rowWeak ν W i X, ⟨X.property.choose,
    fun i => rowWeak_norm ν W i X (.of_forall fun q => X.property.choose_spec (i, q))⟩⟩

theorem genuine_apply (i : ℕ) : (genuine ν W X).val i = rowWeak ν W i X := rfl

theorem genuine_bound {K : ℝ} (hK : ∀ p, ‖X.val p‖ ≤ K) (i : ℕ) :
    ‖(genuine ν W X).val i‖ ≤ K :=
  rowWeak_norm ν W i X (.of_forall fun q => hK (i, q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
