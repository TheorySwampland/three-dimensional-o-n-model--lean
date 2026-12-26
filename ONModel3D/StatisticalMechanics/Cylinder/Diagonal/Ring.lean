module

public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Skew
import Mathlib.Tactic

/-! Real matrix words as finite path sums, allowing a prescribed shift at the closing edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal

open MeasureTheory PhaseDiagram
open scoped Matrix InnerProductSpace

variable {N L : ℕ+} {P : Type}

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

/-- The open path expansion, with the same ordering as the complex kernels in Fold.Path. -/
theorem word_apply (A : Fin (n + 1) → Matrix X X ℝ) (a b : X) :
    (List.ofFn A).prod a b =
      ∑ τ : Fin n → X, ∏ j, A j (Fin.cons (α := fun _ => X) a τ j)
        (Fin.snoc (α := fun _ => X) τ b j) := by
  induction n generalizing a with
  | zero => simp [Fin.snoc]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (n + 1) => X).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_zero,
      Fin.cons_succ]

theorem seam [NeZero n] (A : Fin n → Matrix X X ℝ) (u : X → X) :
    (∑ a, (List.ofFn A).prod a (u a)) =
      ∑ σ : Fin n → X, ∏ j, A j (σ j)
        (if j.val + 1 = n then u (σ (j+1)) else σ (j+1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => X).sum_comp, Fintype.sum_prod_type]
  simp only [word_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun τ _ =>
    Finset.prod_congr rfl fun j _ => congrArg _ ?_
  induction j using Fin.lastCases with
  | last => simp [Fin.consEquiv]
  | cast j =>
    simp [Fin.consEquiv, Fin.coeSucc_eq_succ, j.isLt.ne]

theorem trace_word [NeZero n] (A : Fin n → Matrix X X ℝ) :
    (List.ofFn A).prod.trace = ∑ σ : Fin n → X, ∏ j, A j (σ j) (σ (j+1)) := by
  simpa [Matrix.trace, Matrix.diag] using seam A id

theorem power_seam [NeZero n] (A : Matrix X X ℝ) (u : X → X) :
    (∑ a, (A^n) a (u a)) =
      ∑ σ : Fin n → X, ∏ j, A (σ j)
        (if j.val + 1 = n then u (σ (j+1)) else σ (j+1)) := by
  simpa [List.ofFn_const] using seam (fun _ : Fin n => A) u

theorem trace_power [NeZero n] (A : Matrix X X ℝ) :
    (A^n).trace = ∑ σ : Fin n → X, ∏ j, A (σ j) (σ (j+1)) := by
  simpa [List.ofFn_const] using trace_word (fun _ : Fin n => A)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Diagonal
end
