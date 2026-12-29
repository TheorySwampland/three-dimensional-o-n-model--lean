module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Transport.Gram

/-! The trace defining fidelity is the sum of square roots of the product eigenvalues. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

open scoped MatrixOrder Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q : Matrix I I ℝ}

private theorem square_modulus (hp : 0 ≤ P) (Q : Matrix I I ℝ) :
    let C := CFC.sqrt P * CFC.sqrt Q
    CFC.sqrt (Cᵀ*C) * CFC.sqrt (Cᵀ*C) = CFC.sqrt Q * P * CFC.sqrt Q := by
  intro C
  have h := sqrt_gram C
  rw [sqrt_symmetric] at h
  rw [h]
  unfold C
  rw [transpose_mul,sqrt_symmetric,sqrt_symmetric,mul_assoc,← mul_assoc (CFC.sqrt P),
    CFC.sqrt_mul_sqrt_self P hp,mul_assoc]

theorem fidelity_spectrum (hp : P.PosDef) (hq : Q.PosDef) :
    ∃ (R : Matrix I I ℝ) (d : I → ℝ), IsUnit R ∧
      (P*Q)*R = R * diagonal d ∧ fidelity P Q = ∑ i, Real.sqrt |d i| := by
  let B := CFC.sqrt Q
  let C := CFC.sqrt P * B
  let H := CFC.sqrt (Cᵀ*C)
  have hh : H.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hh' := hh.isHermitian
  let U : Matrix I I ℝ := hh'.eigenvectorUnitary
  let e := hh'.eigenvalues
  let d := fun i => e i * e i
  have hu : U*Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial U,← star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hh'.eigenvectorUnitary
  have huv : Uᵀ*H*U = diagonal e := by
    simpa only [U,e,Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using
      hh'.conjStarAlgAut_star_eigenvectorUnitary
  have hhu : H*U = U * diagonal e := by
    rw [← huv,← mul_assoc,← mul_assoc,hu,one_mul]
  have hsq : (B*P*B)*U = U * diagonal d := by
    have hs : H*H = B*P*B := square_modulus hp.posSemidef.nonneg Q
    rw [← hs,mul_assoc,hhu,← mul_assoc,hhu,mul_assoc,diagonal_mul_diagonal]
  have hb : B*B = Q := CFC.sqrt_mul_sqrt_self Q hq.posSemidef.nonneg
  have hi : IsUnit B := (CFC.isUnit_sqrt_iff _ hq.posSemidef.nonneg).mpr hq.isUnit
  refine ⟨P*B*U,d,(hp.isUnit.mul hi).mul ((isUnit_iff_isUnit_det _).mpr
    (isUnit_det_of_right_inverse hu)),?_,?_⟩
  · calc
      _ = P*B*((B*P*B)*U) := by rw [← hb]; simp only [mul_assoc]
      _ = _ := by rw [hsq,← mul_assoc]
  · change H.trace = _
    have he : H.trace = ∑ i, e i := hh'.trace_eq_sum_eigenvalues
    rw [he]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : 0 ≤ e i := hh.eigenvalues_nonneg i
    dsimp only [d]
    rw [abs_of_nonneg (mul_self_nonneg _),Real.sqrt_mul_self hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
