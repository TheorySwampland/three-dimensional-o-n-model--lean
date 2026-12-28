module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Axes

/-!
# The symmetric traceless tensor of the five rotation coordinates

The normalization is fixed by the diagonal difference x and
the off-diagonal entry −c/4.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Grading

variable {E : Type} [AddCommGroup E] [Module ℝ E] {B : Form E} {A : Action E}
    {x a b c e : E}

def table (x a b c e : E) : Fin 3 → Fin 3 → E
  | 0, 0 => (1/2:ℝ) • x + (1/6:ℝ) • e
  | 1, 1 => (-1/2:ℝ) • x + (1/6:ℝ) • e
  | 2, 2 => (-1/3:ℝ) • e
  | 0, 1 | 1, 0 => (-1/4:ℝ) • c
  | 0, 2 | 2, 0 => (1/2:ℝ) • b
  | 1, 2 | 2, 1 => (1/2:ℝ) • a

def rotate (U : Fin 3 → Fin 3 → E) (i j k l : Fin 3) : E :=
  ((if j = k then U i l else 0) - (if i = k then U j l else 0)) +
    ((if j = l then U k i else 0) - (if i = l then U k j else 0))

theorem table_symm (x a b c e : E) (i j : Fin 3) :
    table x a b c e i j = table x a b c e j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem table_trace (x a b c e : E) : ∑ i, table x a b c e i i = 0 := by
  rw [Fin.sum_univ_three]
  simp only [table]
  module

omit [Module ℝ E] in
theorem rotate_neg (U : Fin 3 → Fin 3 → E) (i j k l : Fin 3) :
    rotate U i j k l = -rotate U j i k l := by
  simp only [rotate]
  module

theorem Axes.turn₀ (h : Axes A x a b c e) (k l : Fin 3) :
    A.T 0 (table x a b c e k l) = rotate (table x a b c e) 1 2 k l := by
  fin_cases k <;> fin_cases l
  all_goals simp [table, rotate, h.x₀, h.a₀, h.b₀, h.c₀, h.e₀]
  all_goals module

theorem Axes.turn₁ (h : Axes A x a b c e) (k l : Fin 3) :
    A.T 1 (table x a b c e k l) = rotate (table x a b c e) 2 0 k l := by
  fin_cases k <;> fin_cases l
  all_goals simp [table, rotate, h.x₁, h.a₁, h.b₁, h.c₁, h.e₁]
  all_goals module

theorem Axes.turn₂ (h : Axes A x a b c e) (k l : Fin 3) :
    A.T 2 (table x a b c e k l) = rotate (table x a b c e) 0 1 k l := by
  fin_cases k <;> fin_cases l
  all_goals simp [table, rotate, h.x₂, h.a₂, h.b₂, h.c₂, h.e₂]
  all_goals module

theorem Axes.covariant (h : Axes A x a b c e) (i j k l : Fin 3) :
    A.M i j (table x a b c e k l) = rotate (table x a b c e) i j k l := by
  fin_cases i <;> fin_cases j
  · simp [rotate]
  · exact h.turn₂ k l
  · exact (congrArg Neg.neg (h.turn₁ k l)).trans (rotate_neg _ _ _ _ _).symm
  · exact (congrArg Neg.neg (h.turn₂ k l)).trans (rotate_neg _ _ _ _ _).symm
  · simp [rotate]
  · exact h.turn₀ k l
  · exact h.turn₁ k l
  · exact (congrArg Neg.neg (h.turn₀ k l)).trans (rotate_neg _ _ _ _ _).symm
  · simp [rotate]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
