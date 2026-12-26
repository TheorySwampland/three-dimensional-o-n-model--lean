module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Definition

/-! The first label on either sign is the point of maximum charge.
The second is the average of the short windows, reflected for the
positive sign. The missing edge is between the two averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Stable Polynomial

def Capped {I : Type} (m : ℕ) (F : Data I) : Prop :=
  ∀ p n, m < p.length ∨ m < n.length → F p n = 0

def insert {I : Type} (F : Data I) (sign : Bool) (x : I) (i : ℕ) : Data I :=
  if sign then fun p n => F (List.replicate i x ++ p) n
  else fun p n => F p (List.replicate i x ++ n)

def addSource {I : Type} (m : ℕ) (F : Data I) (sign : Bool) (x : I) (a : ℂ) : Data I :=
  fun p n => ∑ i ∈ Finset.range (m+1), a^i / i.factorial * insert F sign x i p n

structure Strip (d : ℕ) (F : Data Bool) : Prop extends Stable.Result F where
  pos : 0 < d
  left : ∀ p n, d < p.count true → F p n = 0
  right : ∀ p n, d < n.count true → F p n = 0
  missing : F [false] [false] = 0

def row (i j : ℕ) : List Bool := List.replicate i true ++ List.replicate j false

def entry (F : Data Bool) (i j k l : ℕ) :=
  (F (row i j) (row k l)).re

def weight (F : Data Bool) (j m n : ℕ) : ℝ :=
  entry F (j+m) n (j+n) m /
    (((j+m).factorial : ℝ) * n.factorial * (j+n).factorial * m.factorial)

def series (d : ℕ) (F : Data Bool) (x y u v : ℂ) : Data Bool :=
  addSource (2*d)
    (addSource (2*d) (addSource (2*d) (addSource (2*d) F true true x) false true y)
      true false u)
    false false v

def column (d : ℕ) (F : Data Bool) (t : ℝ) (j : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.range (d-j+1),
    C (∑ n ∈ Finset.range (d-j+1), weight F j m n * t^n) * X^m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
end
