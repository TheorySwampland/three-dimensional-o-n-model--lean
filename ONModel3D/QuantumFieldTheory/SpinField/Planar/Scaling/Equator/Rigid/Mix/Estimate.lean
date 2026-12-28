module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Mix.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sixteen entrywise estimates control the quadratic form for
arbitrary weights. On the diameter only real parts are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix

open Complex
open scoped ComplexConjugate

variable {G K : Entries} {ε δ : ℝ}

def project (G : Entries) : Entries := fun k => ((G k).re : ℂ)

def Jet.table (J : Jet ε) (u : ℝ) : Entries :=
  fun k => ((J.value k + u * J.tangent k : ℝ) : ℂ)

theorem contract_project (w : Row) (hw : ∀ i, (w i).im = 0) (G : Entries) :
    contract w (project G) = contract w G := by
  simp [contract, project, mul_im, mul_re, hw]

theorem Jet.contract (J : Jet ε) (u : ℝ) (w : Row) (hw : ∀ i, (w i).im = 0) :
    Mix.contract w (J.table u) = J.error u w := by
  rw [Mix.contract, Jet.error]
  exact Finset.sum_congr rfl fun k _ => by
    simp [Jet.table, product, mul_re, hw]
    ring

theorem size_le (w : Row) (i : Fin 4) : ‖w i‖^2 ≤ size w :=
  Finset.single_le_sum (f := fun j => ‖w j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem product_le (w : Row) (i j : Fin 4) : ‖w i‖ * ‖w j‖ ≤ size w := by
  linarith only [size_le w i, size_le w j, sq_nonneg (‖w i‖ - ‖w j‖)]

theorem contract_estimate (w : Row) (h : ∀ k, ‖G k - K k‖ ≤ δ / 16) :
    contract w G ≤ contract w K + δ * size w := by
  rw [← sub_le_iff_le_add', contract, contract, ← Finset.sum_sub_distrib]
  refine le_trans (b := ∑ _ : Index, size w * (δ / 16)) (Finset.sum_le_sum ?_) ?_
  · intro k _
    rw [← sub_re, ← mul_sub]
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_conj]
    exact mul_le_mul (product_le w _ _) (h k) (norm_nonneg _)
      ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (product_le w k.1 k.2))
  simp [Index]
  linarith

theorem contract_estimate_real (w : Row) (hw : ∀ i, (w i).im = 0)
    (h : ∀ k, |(G k).re - (K k).re| ≤ δ / 16) :
    contract w G ≤ contract w K + δ * size w := by
  rw [← contract_project w hw G, ← contract_project w hw K]
  apply contract_estimate
  intro k
  rw [project, project, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  exact h k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Mix
end
