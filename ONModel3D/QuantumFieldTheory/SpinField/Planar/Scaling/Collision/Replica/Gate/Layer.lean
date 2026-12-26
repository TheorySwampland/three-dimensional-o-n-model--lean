module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

/-! The crossing unit r is required only against the exterior and
the remaining vertical fields. It need not bound an internal edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open Layer
open Free (Dose Legs)

variable {K : Type}

structure Exposed (ν : State) (f : K → Dose) (U : ℝ) (V : K → ℝ)
    (a b : Site → ℝ) (d : ℕ) (r A B : ℝ) (P N : Legs) (X Y : List Site) : Prop where
  hr : 0 ≤ r
  hA : 0 ≤ A
  hB : 0 ≤ B
  lenP : P.length + X.length ≤ d
  lenN : N.length + Y.length ≤ d
  access : Layer.Access ν f U V a b (P ++ pack X) (N ++ pack Y)
  plus : ∀ i ∈ X, a i ≤ A
  minus : ∀ i ∈ Y, b i ≤ B
  leg : ∀ i ∈ P, i.1 = true → ∀ j ∈ Y, Free.edge ν i.2 j ≤ a i.2 * r
  field : ∀ k i, f k i ≠ 0 → ∀ j ∈ Y, Free.edge ν i j ≤ U * r

variable [Fintype K] [LinearOrder K]

def left (ν : State) (f : K → Dose) (U : ℝ) (V m : K → ℝ) (a b : Site → ℝ) (T : ℝ) :=
  extend ν (Layer.total f Finset.univ) (upper f U m a) (lower f V m b) (cap T)

def right (ν : State) (f : K → Dose) (U : ℝ) (V m : K → ℝ) (a b : Site → ℝ) (T : ℝ) :=
  extend ν (Layer.total f Finset.univ) (lower f V m b) (upper f U m a) (cap T)

def expense (d : ℕ) (T r A B : ℝ) (m l q : ℕ) :=
  Real.exp (4 * cap T ^ 2) *
    cost d (3 * cap T) r (growth (cap T) * A) (growth (cap T) * B) m l *
    growth (cap T) ^ q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
end
