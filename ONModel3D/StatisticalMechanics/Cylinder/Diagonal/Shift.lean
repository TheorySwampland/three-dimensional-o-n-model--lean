module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Definition
import Mathlib.Tactic

/-! Permutation matrices for transverse translations and their passage through a point insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

theorem slide_zero (s : Row P L) : slide 0 s = s := by
  funext z
  simp [slide, delta]

theorem slide_add (d e : ZMod L.val) (s : Row P L) : slide e (slide d s) = slide (d + e) s := by
  funext z
  simp only [slide, delta, Pi.single_add]
  congr 1
  abel

theorem slide_eq {s t : Row P L} (d : ZMod L.val) : slide d s = t ↔ s = slide (-d) t := by
  constructor
  · rintro rfl
    rw [slide_add, add_neg_cancel, slide_zero]
  rintro rfl
  rw [slide_add, neg_add_cancel, slide_zero]

variable [DecidableEq P]

theorem shift_zero (P : Type) [DecidableEq P] (L : ℕ+) : shift P (L := L) 0 = 1 := by
  ext s t
  simp [shift, slide_zero, Matrix.one_apply]

theorem shift_transpose (P : Type) [DecidableEq P] {L : ℕ+} (d : ZMod L.val) :
    (shift P d)ᵀ = shift P (-d) := by
  ext s t
  simp only [shift, Matrix.transpose_apply, Matrix.of_apply, slide_eq d, eq_comm (a := t)]

variable [Fintype P]

theorem shift_mul (A : Mat P L) (d : ZMod L.val) (s t : Row P L) :
    (shift P d * A) s t = A (slide d s) t := by
  simp [shift, Matrix.mul_apply, ite_mul]

theorem mul_shift (A : Mat P L) (d : ZMod L.val) (s t : Row P L) :
    (A * shift P d) s t = A s (slide (-d) t) := by
  simp [shift, Matrix.mul_apply, mul_ite, slide_eq d]

theorem shift_add (P : Type) [Fintype P] [DecidableEq P] {L : ℕ+} (d e : ZMod L.val) :
    shift P d * shift P e = shift P (d + e) := by
  ext s t
  rw [shift_mul]
  simp only [shift, Matrix.of_apply, slide_add]

theorem shift_pow (P : Type) [Fintype P] [DecidableEq P] (L : ℕ+) (n : ℕ) :
    (shift P (L := L) 1)^n = shift P (L := L) n := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, shift_zero]
  | succ n ih => rw [pow_succ, ih, shift_add, Nat.cast_succ]

theorem shift_orthogonal (P : Type) [Fintype P] [DecidableEq P] {L : ℕ+} (d : ZMod L.val) :
    (shift P d)ᵀ * shift P d = 1 := by
  rw [shift_transpose, shift_add, neg_add_cancel, shift_zero]

theorem shift_insert (x : P → Spin N) (f : Spin N → ℝ) (u : Square L) (d : ZMod L.val) :
    shift P d * insert x f u = insert x f (u - delta L d) * shift P d := by
  ext s t
  rw [insert, insert, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : slide d s = t
  · subst t
    simp only [shift, Matrix.of_apply, ite_true, one_mul, mul_one, slide]
  simp [shift, h]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
