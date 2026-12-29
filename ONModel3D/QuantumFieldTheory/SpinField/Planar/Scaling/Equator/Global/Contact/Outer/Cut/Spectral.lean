module

public import UniqueCFT.Entropy.Kosaki.Variation
import Mathlib.Tactic.Linarith

/-! Hard threshold in a real orthonormal eigenbasis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Cut

open Matrix
open UniqueCFT.Entropy.Kosaki
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℝ} {t K E : ℝ}

private theorem transported (U : unitary (Matrix ι ι ℝ)) (v : ι → ℝ) :
    ‖Unitary.conjStarAlgAut ℝ _ U (diagonal v)‖ = ‖v‖ := by
  rw [Unitary.conjStarAlgAut_apply,← Unitary.coe_star,CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]

private theorem rotate_pos (U : unitary (Matrix ι ι ℝ)) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (Unitary.conjStarAlgAut ℝ _ U (diagonal v)).PosSemidef := by
  rw [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose]
  exact (posSemidef_diagonal_iff.mpr hv).mul_mul_conjTranspose_same _

private theorem spectral {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∃ U : unitary (Matrix ι ι ℝ), ∃ v : ι → ℝ,
      (∀ i, 0 ≤ v i) ∧ A = Unitary.conjStarAlgAut ℝ _ U (diagonal v) := by
  refine ⟨hA.isHermitian.eigenvectorUnitary,hA.isHermitian.eigenvalues,hA.eigenvalues_nonneg,?_⟩
  simpa only [RCLike.ofReal_real_eq_id,Function.id_comp] using hA.isHermitian.spectral_theorem

theorem below {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hn : ‖A‖ ≤ K) :
    (K • (1 : Matrix ι ι ℝ) - A).PosSemidef := by
  obtain ⟨U,v,_,hv⟩ := spectral hA
  rw [hv,transported] at hn
  rw [hv,← map_one (Unitary.conjStarAlgAut ℝ _ U),← map_smul,← map_sub,
    ← diagonal_one,← diagonal_smul,diagonal_sub]
  apply rotate_pos
  intro i
  simp only [Pi.smul_apply,smul_eq_mul,mul_one]
  exact sub_nonneg.mpr ((Real.le_norm_self _).trans ((norm_le_pi_norm v i).trans hn))

theorem truncate (X : Matrix ι ι ℝ) (K : ℝ) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ P*P = P ∧
      P*(X*Xᵀ) = X*Xᵀ*P ∧ (P*(X*Xᵀ) - K^2 • P).PosSemidef ∧
      ‖X*Xᵀ - P*(X*Xᵀ)‖ ≤ K^2 := by
  have hA : (X*Xᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose X
  obtain ⟨U,v,hv,he⟩ := spectral hA
  let F := Unitary.conjStarAlgAut ℝ _ U
  change X*Xᵀ = F (diagonal v) at he
  let p (i : ι) : ℝ := if K^2 ≤ v i then 1 else 0
  refine ⟨F (diagonal p),?_,?_,?_,?_,?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial,← star_eq_conjTranspose,← map_star]
    simp only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,diagonal_transpose]
  · rw [← map_mul,diagonal_mul_diagonal]
    congr 2
    funext i
    simp [p]
  · rw [he,← map_mul,← map_mul,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp only [mul_comm]
  · rw [he,← map_mul,← map_smul,← map_sub,diagonal_mul_diagonal,← diagonal_smul,diagonal_sub]
    apply rotate_pos
    intro i
    simp only [Pi.smul_apply,smul_eq_mul,p]
    split <;> simp
    linarith
  rw [he,← map_mul,← map_sub,diagonal_mul_diagonal,diagonal_sub,transported]
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg K)).mpr fun i => ?_
  simp only [Real.norm_eq_abs,p]
  split
  · simpa using sq_nonneg K
  simpa only [zero_mul,sub_zero,abs_of_nonneg (hv i)] using le_of_not_ge ‹¬ K^2 ≤ v i›

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Cut
end
