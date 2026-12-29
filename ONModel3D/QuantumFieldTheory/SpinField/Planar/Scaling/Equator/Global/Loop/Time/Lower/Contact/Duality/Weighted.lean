module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Weighted.Factor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Kernel.Bond

/-! Weighted tensor Cauchy–Schwarz for table entries with a contracted exterior insertion. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator
open Weighted (mix cross_mix outer_pair_bound)

theorem weighted {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [DecidableEq S] (W : Matrix S S ℝ) (hW : W.PosDef)
    (M : S × S → Matrix I I ℂ) (N : S → Matrix J J ℂ) (Y : Matrix J J ℂ) (hY : ‖Y‖ ≤ 1) :
    ‖∑ a : S × S, M a ⊗ₖ (N a.1 * Y * (N a.2)ᴴ)‖^2 ≤
      ‖paired (W ⊗ₖ W) M‖ * ‖paired W⁻¹ N * (paired W⁻¹ N)ᴴ‖ := by
  obtain ⟨Q, hQ⟩ := Light.Slab.Kernel.real_gram_factor hW.posSemidef
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hQ
  let R := Qᵀ⁻¹
  have hd : IsUnit Qᵀ.det := by
    have hdet : IsUnit W.det := hW.det_pos.ne'.isUnit
    rw [hQ, Matrix.det_mul] at hdet
    exact isUnit_of_mul_isUnit_left hdet
  have hQR : Qᵀ*R = 1 := Matrix.mul_nonsing_inv _ hd
  have hRR : Rᵀ*R = W⁻¹ := by
    dsimp only [R]
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, ← Matrix.mul_inv_rev, ← hQ]
  let Q₂ := Q ⊗ₖ Q
  let R₂ := R ⊗ₖ R
  have hqq : Q₂ᵀ*Q₂ = W ⊗ₖ W := by
    change (Qᵀ ⊗ₖ Qᵀ) * (Q ⊗ₖ Q) = _
    rw [← Matrix.mul_kronecker_mul, ← hQ]
  have hqr : Q₂ᵀ*R₂ = 1 := by
    change (Qᵀ ⊗ₖ Qᵀ) * (R ⊗ₖ R) = _
    rw [← Matrix.mul_kronecker_mul, hQR, Matrix.one_kronecker_one]
  have hrr : R₂ᵀ*R₂ = W⁻¹ ⊗ₖ W⁻¹ := by
    change (Rᵀ ⊗ₖ Rᵀ) * (R ⊗ₖ R) = _
    rw [← Matrix.mul_kronecker_mul, hRR]
  let Z (a : S × S) := N a.1 * Y * (N a.2)ᴴ
  have hchange : (∑ k, mix Q₂ M k ⊗ₖ mix R₂ Z k) = ∑ a, M a ⊗ₖ Z a := by
    rw [cross_mix, hqr]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hleft : paired (Q₂ᵀ*Q₂) M = ∑ k, mix Q₂ M k ⊗ₖ (mix Q₂ M k).map (starRingEnd ℂ) :=
    paired_eq Q₂ M
  have hright : paired (R₂ᵀ*R₂) Z = ∑ k, mix R₂ Z k ⊗ₖ (mix R₂ Z k).map (starRingEnd ℂ) :=
    paired_eq R₂ Z
  have hc := Light.Slab.tensor_cauchy (mix Q₂ M) (mix R₂ Z)
  rw [hchange, ← hleft, ← hright, hqq, hrr] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (outer_pair_bound W⁻¹ N Y hY) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
