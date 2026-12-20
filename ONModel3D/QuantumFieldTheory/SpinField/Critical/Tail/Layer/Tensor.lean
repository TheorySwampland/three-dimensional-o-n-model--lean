module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Twist
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Tensor products over disjoint layer blocks. The Hilbert operator
norm bound follows from applying the one-block estimate first to the
rows and then to the columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Matrix
open scoped Matrix.Norms.L2Operator
open scoped Topology InnerProductSpace

open scoped Kronecker

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem norm_reindex_le (e : I ≃ J) (A : Matrix I I ℝ) (B : Matrix J J ℝ)
    (he : ∀ i j, B (e i) (e j) = A i j) : ‖B‖ ≤ ‖A‖ := by
  apply norm_le_of_square _ (norm_nonneg A)
  intro x
  have h (i : I) : (B *ᵥ x) (e i) = (A *ᵥ (x ∘ e)) i := by
    change (∑ j, B (e i) j * x j) = ∑ j, A i j * x (e j)
    rw [← Equiv.sum_comp e]
    simp only [he]
  rw [← Equiv.sum_comp e,← Equiv.sum_comp e (fun j => (x j)^2)]
  simp only [h]
  exact square_le A (x ∘ e)

theorem norm_kronecker_le (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  apply norm_le_of_square _ (by positivity)
  intro x
  let y (j : J) (i : I) := (B *ᵥ (fun l => x (i,l))) j
  have he (i : I) (j : J) : ((A ⊗ₖ B) *ᵥ x) (i,j) = (A *ᵥ y j) i := by
    change (∑ k : I × J, (A ⊗ₖ B) (i,j) k * x k) = ∑ k, A i k * y j k
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = A i k * ∑ l, B j l * x (k,l)
    simp only [kronecker_apply,Finset.mul_sum,mul_assoc]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun i => (x i)^2),Finset.sum_comm,mul_pow]
  simp only [he]
  refine (Finset.sum_le_sum (fun j _ => square_le A (y j))).trans ?_
  rw [← Finset.mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => square_le B (fun l => x (i,l))

omit [Fintype I] [DecidableEq I] in
def copies (A : Matrix I I ℝ) (m : ℕ) : Matrix (Fin m → I) (Fin m → I) ℝ :=
  Matrix.of fun i j => ∏ k, A (i k) (j k)

theorem norm_copies (A : Matrix I I ℝ) (m : ℕ) : ‖copies A m‖ ≤ ‖A‖^m := by
  induction m with
  | zero =>
    rw [pow_zero]
    apply norm_le_of_square _ zero_le_one
    intro x
    simp [Matrix.mulVec_apply,dotProduct,copies,Matrix.row]
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m+1) => I)
    have he (p q : I × (Fin m → I)) :
        copies A (m+1) (e p) (e q) = (A ⊗ₖ copies A m) p q := by
      change (∏ k, A ((e p) k) ((e q) k)) = A p.1 q.1 * ∏ k, A (p.2 k) (q.2 k)
      rw [Fin.prod_univ_succ]
      simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    rw [pow_succ']
    exact (norm_reindex_le e _ _ he).trans
      ((norm_kronecker_le A _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _)))

omit [Fintype I] [DecidableEq I] in
def tensor {m : ℕ} (x : Fin m → I → ℝ) (a : Fin m → I) : ℝ := ∏ i, x i (a i)

omit [DecidableEq I] in
theorem tensor_pair {m : ℕ} (A : Matrix I I ℝ) (x y : Fin m → I → ℝ) :
    tensor x ⬝ᵥ (copies A m *ᵥ tensor y) = ∏ i, (x i ⬝ᵥ (A *ᵥ y i)) := by
  change (∑ a : Fin m → I, (∏ i, x i (a i)) *
      ∑ b : Fin m → I, (∏ i, A (a i) (b i)) * ∏ i, y i (b i)) =
    ∏ i, ∑ j, x i j * ∑ k, A j k * y i k
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib,Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
