module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Square.Cross

/-! Separate the four boundary factors on each of the two sheets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Thread

open scoped Kronecker

variable {P J : Type*}

abbrev Four (S : Type*) := (S × S) × (S × S)

def price (w : Matrix P P ℝ) (z : Four (P × P)) : ℝ :=
  w z.1.1.1 z.1.1.2 * w z.1.2.1 z.1.2.2 * w z.2.1.1 z.2.1.2 * w z.2.2.1 z.2.2.2

def cell (x y : P × P) : (P × P) × (P × P) := ((x.1,y.1),(x.2,y.2))

def sum [Fintype P] (w : Matrix P P ℝ) (A : (P × P) × (P × P) → Matrix J J ℂ) :
    Matrix J J ℂ :=
  ∑ i, ∑ j, (((w ⊗ₖ w) i j : ℝ) : ℂ) • A (i,j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Thread
end
