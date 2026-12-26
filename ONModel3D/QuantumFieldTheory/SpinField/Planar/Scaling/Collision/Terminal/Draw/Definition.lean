module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Degree.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Assign.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Zero

/-! Draw one coefficient from each copy when its two charges agree.
The extra positive legs in the two copies are counted by a and c. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal

open Replica (tags)
open Replica.Probe (assign)

def draw (b : ℕ → ℝ) (i j : ℕ) : ℝ := if i = j then b i else 0

def total {I : Type} (b : ℕ → ℝ) (p n : List I) (a c : ℕ) : ℝ :=
  ∑ σ, ∑ τ, draw b ((tags true (assign p σ)).length + a) (tags true (assign n τ)).length *
    draw b ((tags false (assign p σ)).length + c) (tags false (assign n τ)).length

@[simp] theorem draw_self (b : ℕ → ℝ) (i : ℕ) : draw b i i = b i := ite_eq_left rfl

theorem draw_of_ne (b : ℕ → ℝ) {i j : ℕ} (h : i ≠ j) : draw b i j = 0 := ite_eq_right h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal
end
