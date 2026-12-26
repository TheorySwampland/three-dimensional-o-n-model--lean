module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Definition

/-! The three nonzero edges have multiplicities j,m,n. The two
short edges use m and n slots, while j uses slots at both ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Stable

def triangle (d : ℕ) (A : ℕ → ℕ → ℕ → ℂ) :=
  ∑ j ∈ Finset.range (d+1), ∑ m ∈ Finset.range (d-j+1),
    ∑ n ∈ Finset.range (d-j+1), A j m n

def box (d : ℕ) (F : Data Bool) (q : ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℂ) :=
  ∑ l ∈ Finset.range (2*d+1), ∑ n ∈ Finset.range (2*d+1),
    ∑ k ∈ Finset.range (2*d+1), ∑ i ∈ Finset.range (2*d+1),
      A i n k l * F (row i n) (row k (l+q))

def monomial (x y u v : ℂ) (i n k l : ℕ) : ℂ :=
  v^l / l.factorial * (u^n / n.factorial * (y^k / k.factorial * (x^i / i.factorial)))

def power (F : Data Bool) (r t : ℝ) (s : ℂ) (j m n : ℕ) : ℂ :=
  (weight F j m n : ℂ) * (r:ℂ)^j * (t:ℂ)^n * s^m

def slope (F : Data Bool) (r t : ℝ) (s : ℂ) (j m n : ℕ) : ℂ :=
  (weight F j m n : ℂ) * (r:ℂ)^j * (t:ℂ)^n * m * s^(m-1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
end
