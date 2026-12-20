module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Matrix
public import Mathlib.Data.ZMod.Basic

/-! Expanding a trace of a matrix power as ordered products around
the periodic time coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Matrix
open scoped Matrix.Norms.L2Operator
open scoped Topology InnerProductSpace

variable {I : Type} {n : ℕ}

theorem sum_cons [Fintype I] (F : (Fin (n+1) → I) → ℝ) :
    ∑ x, F x = ∑ i, ∑ y : Fin n → I, F (Fin.cons i y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => I)) F,Fintype.sum_prod_type]
  rfl

def path (A : Matrix I I ℝ) (i j : I) (y : Fin n → I) : ℝ :=
  ∏ k : Fin (n+1), A ((Fin.cons i y : Fin (n+1) → I) k)
    ((Fin.snoc y j : Fin (n+1) → I) k)

theorem path_cons (A : Matrix I I ℝ) (i j h : I) (y : Fin n → I) :
    path A i j (Fin.cons h y) = A i h * path A h j y := by
  rw [path,← Fin.cons_snoc_eq_snoc_cons,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,path]

theorem snoc_rotate (i : I) (y : Fin n → I) (k : Fin (n+1)) :
    (Fin.snoc y i : Fin (n+1) → I) k = (Fin.cons i y : Fin (n+1) → I) (k+1) := by
  induction k using Fin.lastCases with
  | last => simp only [Fin.snoc_last,Fin.last_add_one,Fin.cons_zero]
  | cast k => simp only [Fin.snoc_castSucc,Fin.coeSucc_eq_succ,Fin.cons_succ]

variable [Fintype I] [DecidableEq I]

theorem pow_path (A : Matrix I I ℝ) (i j : I) (n : ℕ) :
    (A^(n+1)) i j = ∑ y : Fin n → I, path A i j y := by
  induction n generalizing i with
  | zero =>
    rw [Fintype.sum_unique,path,Fin.prod_univ_one]
    rw [Fin.cons_zero,pow_one]
    exact congrArg (A i) (Fin.snoc_last (α := fun _ : Fin 1 => I) j default).symm
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,sum_cons]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ih,Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => (path_cons A i j h y).symm

theorem trace_cycle (A : Matrix I I ℝ) (L : ℕ) [NeZero L] :
    (A^L).trace = ∑ b : ZMod L → I, ∏ k, A (b k) (b (k+1)) := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change (A^(n+1)).trace = ∑ b : Fin (n+1) → I, ∏ k, A (b k) (b (k+1))
    rw [Matrix.trace,sum_cons]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply,pow_path]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [path,snoc_rotate]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
