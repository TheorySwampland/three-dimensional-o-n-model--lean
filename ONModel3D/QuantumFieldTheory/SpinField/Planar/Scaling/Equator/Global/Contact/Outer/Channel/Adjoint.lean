module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Definition

/-! Moving the active operator across the trace exchanges the two actions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

theorem map_adjoint (c : Channel A B) (ρ : Matrix A A ℝ) (x : Matrix B B ℝ) :
    ((c.map ρ) * x).trace = (ρ * c.pull x).trace := by
  rw [map,pull,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem pull_transpose (c : Channel A B) (x : Matrix B B ℝ) :
    c.pull xᵀ = (c.pull x)ᵀ := by
  simp only [pull,transpose_sum,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem pull_one (c : Channel A B) : c.pull (1 : Matrix B B ℝ) = 1 := by
  simp only [pull,Matrix.mul_one,c.total]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
