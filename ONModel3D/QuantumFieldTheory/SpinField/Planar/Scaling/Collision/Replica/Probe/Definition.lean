module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Weight

/-! A physical word with additional probe legs. The only exceptional
two-point entries are the direct same-layer edges between probes.
They retain the bare two-point function with coefficient one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] (g : NonGaussian.Bridge.Graph I E)

def insert (v : I → ℝ) (P N : List (Bool × I)) (F : Sample I → ℝ) : ℝ :=
  mean g fun s => word (spin s) P N * tilt v s * F s

def single (i : I) (s : Sample I) := overlap s i / 2

def load (a b : I → ℝ) (P N : List (Bool × I)) :=
  (P.map fun i => a i.2).prod * (N.map fun j => b j.2).prod

structure Frame (v : I → ℝ) (hv : 0 ≤ v) (a b : I → ℝ) (r : ℝ) (P N : List (Bool × I))
    (S : Set I) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hr : 0 ≤ r
  old : ∀ i ∈ P, ∀ j ∈ N, response (double g v hv) 1 i j ≤ a i.2 * b j.2
  source : ∀ i ∈ P, ∀ j : Bool × I, j.2 ∈ S → response (double g v hv) 1 i j ≤ a i.2 * r
  target : ∀ i : Bool × I, i.2 ∈ S → ∀ j ∈ N, response (double g v hv) 1 i j ≤ r * b j.2
  pair : ∀ i j : Bool × I, i.2 ∈ S → j.2 ∈ S →
    response (double g v hv) 1 i j ≤
      (if i.1 = j.1 then response g 1 i.2 j.2 else 0) + r ^ 2

def fee (d : ℕ) : ℝ := 32 * ((d+4).factorial : ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe
end
