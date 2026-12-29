module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic

/-! A finite family of real Kraus operators with identity total
effect. Its two actions use the same family in opposite order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Matrix

structure Channel (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] where
  n : ℕ
  op : Fin n → Matrix B A ℝ
  total : ∑ i, (op i)ᵀ * op i = 1

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def Channel.map (c : Channel A B) (ρ : Matrix A A ℝ) : Matrix B B ℝ :=
  ∑ i, c.op i * ρ * (c.op i)ᵀ

def Channel.pull (c : Channel A B) (x : Matrix B B ℝ) : Matrix A A ℝ :=
  ∑ i, (c.op i)ᵀ * x * c.op i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
