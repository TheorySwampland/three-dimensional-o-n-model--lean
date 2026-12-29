module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer.Core
import UniqueCFT.Entropy.MatrixTraceRestriction

/-! Discarding a factor and adjoining a normalized independent factor
are trace-test contractions. Apply each operation once per marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix UniqueCFT.Entropy
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]

private def attachOp (e : D ≃ A × B) (R : Matrix B B ℝ) (j : B) :
    Matrix D A ℝ :=
  .of fun v a => if (e v).1 = a then R (e v).2 j else 0

omit [DecidableEq B] [DecidableEq D] in
private theorem attach_effect (e : D ≃ A × B) (R : Matrix B B ℝ) (j : B) :
    (attachOp e R j)ᵀ * attachOp e R j = (∑ b, R b j * R b j) • (1 : Matrix A A ℝ) := by
  ext a a'
  rw [Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_prod_type_right]
  by_cases ha : a = a'
  · subst a'
    simp [attachOp, ite_mul, mul_ite]
  · simp [attachOp, ite_mul, mul_ite, ha, Ne.symm ha]

private def appendState (e : D ≃ A × B) (R : Matrix B B ℝ)
    (hR : (R * Rᵀ).trace = 1) : Channel A D where
  n := Fintype.card B
  op i := attachOp e R ((Fintype.equivFin B).symm i)
  total := by
    rw [(Fintype.equivFin B).symm.sum_comp
      (fun j => (attachOp e R j)ᵀ * attachOp e R j)]
    simp_rw [attach_effect, ← Finset.sum_smul]
    have he : (∑ j, ∑ b, R b j * R b j) = 1 := by
      rw [Finset.sum_comm]
      simpa only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply] using hR
    simp [he]

omit [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D] in
private theorem attach_map_entry (e : D ≃ A × B) (R : Matrix B B ℝ) (j : B)
    (ρ : Matrix A A ℝ) (v w : D) :
    (attachOp e R j * ρ * (attachOp e R j)ᵀ) v w =
      ρ (e v).1 (e w).1 * (R (e v).2 j * R (e w).2 j) := by
  simp [Matrix.mul_apply, attachOp, ite_mul, mul_ite, mul_assoc, mul_left_comm]

omit [DecidableEq B] in
private theorem attach_map (e : D ≃ A × B) (R : Matrix B B ℝ)
    (hR : (R * Rᵀ).trace = 1) (ρ : Matrix A A ℝ) :
    (appendState e R hR).map ρ = Matrix.reindex e.symm e.symm (ρ ⊗ₖ (R * Rᵀ)) := by
  ext v w
  rw [map, Matrix.sum_apply]
  change (∑ i : Fin (Fintype.card B),
    (attachOp e R ((Fintype.equivFin B).symm i) * ρ *
      (attachOp e R ((Fintype.equivFin B).symm i))ᵀ) v w) = _
  simp_rw [attach_map_entry]
  simp only [reindex_apply,
    submatrix_apply, Equiv.symm_symm, kroneckerMap_apply, Matrix.mul_apply,
    transpose_apply, Finset.mul_sum]
  exact (Fintype.equivFin B).symm.sum_comp
    (fun j => ρ (e v).1 (e w).1 * (R (e v).2 j * R (e w).2 j))

theorem Close.attach {δ : ℝ} {ρ σ : Matrix A A ℝ} (h : Close δ ρ σ) (hδ : 0 ≤ δ)
    (e : D ≃ A × B) {τ : Matrix B B ℝ} (hτ : τ.PosSemidef) (hr : τ.trace = 1) :
    Close δ (Matrix.reindex e.symm e.symm (ρ ⊗ₖ τ)) (Matrix.reindex e.symm e.symm (σ ⊗ₖ τ)) := by
  let R := CFC.sqrt τ
  have hR : R * Rᵀ = τ := by
    have hs : Rᵀ = R := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (CFC.sqrt_nonneg τ).posSemidef.isHermitian.eq
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self τ hτ.nonneg
  have hrt : (R * Rᵀ).trace = 1 := hR ▸ hr
  have hh := h.map hδ (appendState e R hrt)
  rwa [attach_map, attach_map, hR] at hh

theorem Close.rightMarginal {δ : ℝ} {ρ σ : Matrix (A × B) (A × B) ℝ}
    (h : Close δ ρ σ) (hδ : 0 ≤ δ) : Close δ (traceRight ρ) (traceRight σ) := by
  have he : traceRight (Matrix.reindex (Equiv.refl (A × B)) (Equiv.refl (A × B))
      (ρ - σ)) = traceRight ρ - traceRight σ := by
    ext i j
    simp [traceRight_apply, Matrix.reindex_apply, Finset.sum_sub_distrib]
  intro X
  simpa only [he] using Mutual.traceRight_reindex_close (Equiv.refl (A × B)) hδ h X

theorem Close.leftMarginal {δ : ℝ} {ρ σ : Matrix (A × B) (A × B) ℝ}
    (h : Close δ ρ σ) (hδ : 0 ≤ δ) : Close δ (traceLeft ρ) (traceLeft σ) := by
  have he : traceRight (Matrix.reindex (Equiv.prodComm A B) (Equiv.prodComm A B)
      (ρ - σ)) = traceLeft ρ - traceLeft σ := by
    ext i j
    simp [traceRight_apply, traceLeft_apply, Matrix.reindex_apply, Finset.sum_sub_distrib]
  intro X
  simpa only [he] using Mutual.traceRight_reindex_close (Equiv.prodComm A B) hδ h X

theorem Close.product {δ : ℝ} {ρ σ : Matrix (A × B) (A × B) ℝ}
    (h : Close δ ρ σ) (hδ : 0 ≤ δ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hr : ρ.trace = 1) (hs : σ.trace = 1) :
    Close (2 * δ) (Mutual.product ρ) (Mutual.product σ) := by
  have h₁ : Close δ (Mutual.product ρ) (traceRight σ ⊗ₖ traceLeft ρ) :=
    (h.rightMarginal hδ).attach hδ (Equiv.refl (A × B)) (traceLeft_posSemidef hρ)
      ((trace_traceLeft ρ).trans hr)
  have h₂ := (h.leftMarginal hδ).attach hδ (Equiv.prodComm A B) (traceRight_posSemidef hσ)
    ((trace_traceRight σ).trans hs)
  have swap (T : Matrix B B ℝ) :
      Matrix.reindex (Equiv.prodComm A B).symm (Equiv.prodComm A B).symm
        (T ⊗ₖ traceRight σ) = traceRight σ ⊗ₖ T := by
    ext ⟨i,j⟩ ⟨i',j'⟩
    exact mul_comm _ _
  rw [swap, swap] at h₂
  simpa only [two_mul, Mutual.product] using h₁.trans h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
