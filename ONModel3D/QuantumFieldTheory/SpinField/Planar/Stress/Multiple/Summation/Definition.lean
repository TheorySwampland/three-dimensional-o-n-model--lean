module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Module.Pi

/-! # Backward differences on an orthant with zero extension -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation

variable {ι E U : Type*}

/-- The dominating scalar sequence is independent of the parameter. -/
def Dominated [NormedAddCommGroup E] (f : (ι → ℕ) → U → E) : Prop :=
  ∃ b : (ι → ℕ) → ℝ, Summable b ∧ ∀ n u, ‖f n u‖ ≤ b n

variable [DecidableEq ι]

/-- A causal shift, equal to zero on the boundary face. -/
def lag [Zero E] (i : ι) (f : (ι → ℕ) → E) (n : ι → ℕ) : E :=
  if 0 < n i then f (Function.update n i (n i - 1)) else 0

variable [AddCommGroup E] [Module ℝ E]

/-- An elementary factor of the annihilating polynomial in one coordinate. -/
def D (i : ι) (q : ℝ) (f : (ι → ℕ) → E) (n : ι → ℕ) : E :=
  f n - q • lag i f n

/-- Compose the listed factors with the head acting last. -/
def applyList : List (ι × ℝ) → ((ι → ℕ) → E) → (ι → ℕ) → E
  | [], f => f
  | a::l, f => D a.1 a.2 (applyList l f)

theorem D_apply (i : ι) (q : ℝ) (f : (ι → ℕ) → E) (n : ι → ℕ) :
    D i q f n = f n - q • (if 0 < n i then f (Function.update n i (n i - 1)) else 0) := rfl

@[simp] theorem applyList_nil (f : (ι → ℕ) → E) : applyList [] f = f := rfl

@[simp] theorem applyList_cons (a : ι × ℝ) (l : List (ι × ℝ)) (f : (ι → ℕ) → E) :
    applyList (a::l) f = D a.1 a.2 (applyList l f) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation
end
