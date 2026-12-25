module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Norm

/-! Rows of a matrix up to a time, and the cost of a family of prefix products,
positive/dominance.md (5) and positive/creation.md (4). Definitions only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten


open Matrix

variable {m n k : Type}

/-- The rows with the time at most `s`. -/
def early (t : m → ℕ) (s : ℕ) (V : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun x i => if t x ≤ s then V x i else 0

/-- The family `Z s` is a prefix product `Xᵀ J_s V` with `‖X‖ ‖V‖₄ ≤ c`. -/
def Cost [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] (Z : ℕ → Matrix k n ℝ)
    (c : ℝ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (t : R → ℕ) (X : Matrix R k ℝ) (V : Matrix R n ℝ),
    (∀ s, Z s = Xᵀ * early t s V) ∧ top X * norm 4 V ≤ c

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
