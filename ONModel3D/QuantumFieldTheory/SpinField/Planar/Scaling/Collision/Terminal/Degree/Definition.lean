module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! In the folded word of endpoint/degree.md (4) two positive legs
are distinguished. The index k counts the other positive legs, so
there are k+2 negative legs. Multiplicities count ordered choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal

/-- The distinguished legs both go to the first copy or both to the second. -/
def same (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (k+2).choose (i+2) * b (i+2) * b (k-i)) +
     ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (k+2).choose i * b i * b (k+2-i)

/-- One distinguished leg goes to each copy, in either order. -/
def different (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (k+2).choose (i+1) * b (i+1) * b (k+1-i)

def Comparison (b : ℕ → ℝ) (s : ℝ) : Prop :=
  ∀ k : ℕ, same b k ≤ s * different b k

structure Degree (b : ℕ → ℝ) (d : ℕ) : Prop where
  pos : 0 < d
  positive : ∀ k : ℕ, k ≤ d → 0 < b k
  zero : ∀ k : ℕ, d < k → b k = 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal
end
