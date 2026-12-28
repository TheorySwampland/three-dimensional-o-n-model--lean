module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Sector

/-! A spin-two primary family in a fixed angular representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin

open StressTensor.Unitarity Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Family (E : Type*) := Fin 3 → Fin 3 → E

def action (q : Family E) (a b i j : Fin 3) : E :=
  (if i = a then q b j else 0) - (if i = b then q a j else 0) +
  ((if j = a then q i b else 0) - (if j = b then q i a else 0))

structure Covariant (A : Angular E) (q : Family E) : Prop where
  symmetric : ∀ i j, q i j = q j i
  traceless : (∑ i, q i i) = 0
  X : ∀ i j, A.X (q i j) = action q 0 1 i j
  Y : ∀ i j, A.Y (q i j) = action q 0 2 i j
  Z : ∀ i j, A.Z (q i j) = action q 1 2 i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin
end
