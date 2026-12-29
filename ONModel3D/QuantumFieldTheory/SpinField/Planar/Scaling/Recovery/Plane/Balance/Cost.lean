module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Cycle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Diagonal

/-! A weighted trace estimate for the product of two positive matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

open scoped MatrixOrder Matrix.Norms.L2Operator

section Ordered
variable {I : Type*} [Fintype I] [LinearOrder I]

theorem factor_cost {P Q : Matrix I I ℝ} (hp : P.PosDef) (hq : Q.PosDef)
    (A B C : Matrix I I ℝ) (hB : IsUnit B) (hC : IsUnit C) (he : A*B*C = P*Q) :
    fidelity P Q ^ 4 ≤ (Aᵀ*A).trace * (Cᵀ*C).trace * nuclear B ^ 2 := by
  obtain ⟨R,d,hR,hD,hf⟩ := fidelity_spectrum hp hq
  rw [← he] at hD
  obtain ⟨U,V,W,hu,hv,hw,hg⟩ := cycle_diagonal A B C R d hB hC hR hD
  rw [hf]
  refine (diagonal_cost (Uᵀ*A*W).diag (Wᵀ*B*V).diag (Vᵀ*C*U).diag d hg).trans ?_
  have h₁ := diag_energy A U W hu hw
  have h₂ := diag_energy C V U hv hu
  have h₃ := diag_nuclear B W V hw hv
  have ha₀ : 0 ≤ (Aᵀ*A).trace := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) h₁
  have hc₀ : 0 ≤ (Cᵀ*C).trace := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) h₂
  exact mul_le_mul (mul_le_mul h₁ h₂ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha₀)
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h₃ 2) (sq_nonneg _)
    (mul_nonneg ha₀ hc₀)

private theorem weighted_ordered {P Q a b : Matrix I I ℝ}
    (hp : P.PosDef) (hq : Q.PosDef) (ha : a.PosDef) (hb : b.PosDef) :
    fidelity P Q ^ 4 ≤ a.trace * b.trace *
      nuclear ((CFC.sqrt a)⁻¹ * (P*Q) * (CFC.sqrt b)⁻¹) ^ 2 := by
  let A := CFC.sqrt a
  let B := CFC.sqrt b
  have hi : IsUnit A := (CFC.isUnit_sqrt_iff _ ha.posSemidef.nonneg).mpr ha.isUnit
  have hj : IsUnit B := (CFC.isUnit_sqrt_iff _ hb.posSemidef.nonneg).mpr hb.isUnit
  have ha' : A * A⁻¹ = 1 := mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hi)
  have hb' : B⁻¹ * B = 1 := nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hj)
  have ha₁ : IsUnit A⁻¹ := (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse ha')
  have hb₁ : IsUnit B⁻¹ := (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hb')
  have hm : A * (A⁻¹ * (P*Q) * B⁻¹) * B = P*Q := by
    rw [← mul_assoc,← mul_assoc,ha',one_mul,mul_assoc,hb',mul_one]
  have ht := factor_cost hp hq A _ B ((ha₁.mul (hp.isUnit.mul hq.isUnit)).mul hb₁) hj hm
  have hg (D : Matrix I I ℝ) (hD : D.PosDef) : (CFC.sqrt D)ᵀ * CFC.sqrt D = D := by
    rw [sqrt_symmetric,CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg]
  simpa only [A,B,hg a ha,hg b hb] using ht

end Ordered

theorem weighted_definite {I : Type*} [Fintype I] [dec : DecidableEq I]
    {P Q a b : Matrix I I ℝ} (hp : P.PosDef) (hq : Q.PosDef)
    (ha : a.PosDef) (hb : b.PosDef) :
    fidelity P Q ^ 4 ≤ a.trace * b.trace *
      nuclear ((CFC.sqrt a)⁻¹ * (P*Q) * (CFC.sqrt b)⁻¹) ^ 2 := by
  let lo : LinearOrder I := LinearOrder.lift' _ (Fintype.equivFin I).injective
  have he : dec = lo.toDecidableEq := Subsingleton.elim _ _
  cases he
  exact weighted_ordered hp hq ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
