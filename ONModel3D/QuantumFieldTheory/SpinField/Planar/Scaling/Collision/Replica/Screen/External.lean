module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Definition

/-! Only opposite charges in the same physical copy need to have
separated supports. In particular a single vertical probe can occur
as a pair of external legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain

open NonGaussian.Bridge

variable {I E : Type}

structure Allowed (r : I → ℝ) (S : I → I → Prop) (P N : List (Bool × I)) : Prop where
  plain : ∀ x ∈ P, ∀ y ∈ N, x.1 = y.1 → S x.2 y.2
  source : ∀ x ∈ P, ∀ j, r j ≠ 0 → S x.2 j
  target : ∀ y ∈ N, ∀ i, r i ≠ 0 → S i y.2

variable [Fintype I] [Fintype E]

def linear (g : Graph I E) (v w : I → ℝ) (P N : List (Bool × I)) :=
  physical g v P N + ∑ i, w i * ∑ l : Bool,
    physical g v ((l,i)::P) ((!l,i)::N)

def loss (d : ℕ) (L u : ℝ) :=
  Real.exp (4*u*L) * price d (3*L) * (3*u)^2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain
end
