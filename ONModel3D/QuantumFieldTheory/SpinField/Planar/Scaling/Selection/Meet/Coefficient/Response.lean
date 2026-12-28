module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Bound
import Mathlib.Tactic.Positivity

/-! Ordered multilinear division of the row by its normalization.
The diagonal is the scalar series of the real posterior tilt. The
supremum operator estimate is independent of the number of letters
and of the smallest word probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient

open UniqueCFT.Report Finset PowerSeries
open scoped Classical

variable {Ω : Type} [Fintype Ω]

def row (q : Law Ω) (n : ℕ) : (Ω → ℝ) [×n]→L[ℝ] TestDual Ω :=
  raw q n - ∑ i : Fin n, tensor (Nat.sub_add_cancel i.isLt.le)
    (row q i.val) (normalizer q (n-i.val))
termination_by n
decreasing_by exact i.isLt

variable (q : Law Ω)

theorem row_apply (n : ℕ) (L X : Ω → ℝ) :
    row q n (fun _ => L) X = coeff n (Taylor.response q L X) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [row,_root_.sub_apply,_root_.sub_apply,raw_apply,Taylor.recursion,
      _root_.sum_apply,_root_.sum_apply,← Fin.sum_univ_eq_sum_range]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [tensor_apply,normalizer_apply,_root_.smul_apply,ih i.val i.isLt,smul_eq_mul,mul_comm]

theorem row_norm (n : ℕ) : ‖row q n‖ ≤ 3^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let F (i : Fin n) := tensor (Nat.sub_add_cancel i.isLt.le)
      (row q i.val) (normalizer q (n-i.val))
    have hu : ‖∑ i, F i‖ ≤ ∑ i, ‖F i‖ := norm_sum_le univ F
    rw [row,← Taylor.cost,← Fin.sum_univ_eq_sum_range]
    refine (norm_sub_le _ _).trans (add_le_add (raw_norm q n) (hu.trans (sum_le_sum ?_)))
    intro i _
    unfold F
    rw [tensor_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) (normalizer_norm _ _)).trans
      ((ih _ i.isLt).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

theorem base (v : Fin 0 → Ω → ℝ) (X : Ω → ℝ) : row q 0 v X = q.mean X := by
  rw [Subsingleton.elim v (fun _ : Fin 0 => (0 : Ω → ℝ)),row_apply,Taylor.zero]

theorem tangent (L X : Ω → ℝ) :
    row q 1 (fun _ => L) X =
      q.mean (fun x => X x * L x) - q.mean X * q.mean L := by
  rw [row_apply,Taylor.one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient
