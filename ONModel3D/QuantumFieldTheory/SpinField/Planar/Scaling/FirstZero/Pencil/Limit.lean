module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Response

/-! Coefficient bounds retained by a limiting pencil. The trace at the
origin uses only the covariance with the new positive window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Filter
open scoped Topology

structure Control (c : Data) (C B : ℝ) : Prop where
  bound : Bound c C
  nonneg : 0 ≤ C
  vacuum : c 0 0 = 1
  trace : c 0 1 = (B : ℂ)
  real : ∀ j k, c j k = (‖c j k‖ : ℂ)
  left : ∀ j k : ℕ, ((j : ℝ) + 1) * ‖c (j+1) k‖ ≤ C * ‖c j k‖
  right : ∀ j k : ℕ, ((k : ℝ) + 1) * ‖c j (k+1)‖ ≤ B * ‖c j k‖

def Tracks {ι : Type*} (L : Filter ι) (μ : FieldLaw 2) (A : Source)
    (f : ι → RealTest) (c : Data) : Prop :=
  ∀ j k, Tendsto (fun i => coeff μ A (f i) j k) L (𝓝 (c j k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
end
