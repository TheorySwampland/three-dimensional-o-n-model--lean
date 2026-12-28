module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The limit Gram matrix of the four real paths. Two rank-one
directions carry the unweighted window and the frequency cutoff.
Only the second moment of that cutoff is replaced by an upper bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Complex
open scoped InnerProductSpace ComplexConjugate

abbrev Row := Fin 4 → ℂ
abbrev Entries := Index → ℂ

def contract (w : Row) (G : Entries) :=
  ∑ k : Index, (conj (w k.1) * w k.2 * G k).re

def rank (x y : Row) : Entries := fun k => conj (x k.1) * y k.2

def original (e : ℂ) : Row := ![1, e, 0, 0]

def cutoff (e : ℂ) : Row := ![0, 0, 1, e]

def matrix (e : ℂ) (p q : ℝ) : Entries :=
  rank (original e) (original e) +
    p • (rank (original e) (cutoff e) + rank (cutoff e) (original e)) +
    q • rank (cutoff e) (cutoff e)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def entries (X : Fin 4 → H) : Entries := fun k => ⟪X k.1, X k.2⟫_ℂ

theorem contract_entries (w : Row) (X : Fin 4 → H) :
    contract w (entries X) = ‖combine w X‖^2 := by
  have h : ‖combine w X‖^2 = (⟪combine w X, combine w X⟫_ℂ).re := by
    simp [inner_self_eq_norm_sq_to_K, sq]
  rw [h, contract, Fintype.sum_prod_type]
  simp only [entries, combine, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, re_sum, mul_left_comm, mul_assoc]

theorem contract_rank (w x y : Row) :
    contract w (rank x y) = (conj (∑ i, w i * x i) * (∑ j, w j * y j)).re := by
  rw [contract, Fintype.sum_prod_type, map_sum, Finset.sum_mul, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rank, map_mul]
  congr 1
  ring

theorem contract_add (w : Row) (G K : Entries) :
    contract w (G + K) = contract w G + contract w K := by
  simp only [contract, Pi.add_apply, mul_add, add_re, Finset.sum_add_distrib]

theorem contract_smul (w : Row) (b : ℝ) (G : Entries) :
    contract w (b • G) = b * contract w G := by
  rw [contract, contract, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, mul_smul_comm]
  simp

private theorem norm_term (z : ℂ) : (conj z * z).re = ‖z‖^2 := by
  rw [mul_comm, mul_conj, ofReal_re, normSq_eq_norm_sq]

private theorem real_symm (x y : ℂ) : (conj y * x).re = (conj x * y).re := by
  simp only [mul_re, conj_re, conj_im]
  ring

theorem contract_matrix (w : Row) (e : ℂ) (p q : ℝ) :
    contract w (matrix e p q) = ‖w 0 + e*w 1‖^2 +
      2*p*(conj (w 0 + e*w 1) * (w 2 + e*w 3)).re + q * ‖w 2 + e*w 3‖^2 := by
  have hx : ∑ i, w i * original e i = w 0 + e*w 1 := by
    simp [Fin.sum_univ_succ, original, mul_comm]
  have hy : ∑ i, w i * cutoff e i = w 2 + e*w 3 := by
    simp [Fin.sum_univ_succ, cutoff, mul_comm]
  simp only [matrix, contract_add, contract_smul, contract_rank, hx, hy, norm_term]
  rw [real_symm (w 0 + e*w 1)]
  ring

theorem contract_le (w : Row) (e : ℂ) {p q M : ℝ} (hq : q ≤ M^2) :
    contract w (matrix e p q) ≤ gram e p M w := by
  rw [contract_matrix, gram, power]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hq (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
