module

public import Mathlib.Analysis.Matrix.Order
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Extend

/-! # Matching matrix columns with the same Gram matrix -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Matrix WithLp
open UniqueCFT.GNS.Spectrum.Wick (SameGram)
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

theorem match_gram {I F : Type*} [Fintype I] [Fintype F] [DecidableEq I] [DecidableEq F]
    {A B : Matrix I F ℂ} (h : Aᴴ * A = Bᴴ * B) :
    ∃ X : Matrix I I ℂ, ‖X‖ ≤ 1 ∧ X * A = B ∧ Xᴴ * B = A := by
  let a (j : F) : EuclideanSpace ℂ I := toLp 2 (Aᵀ j)
  let b (j : F) : EuclideanSpace ℂ I := toLp 2 (Bᵀ j)
  have hgram : SameGram a b := by
    intro j k
    simpa only [a, b, inner_matrix_col_col] using congrFun (congrFun h.symm j) k
  obtain ⟨T, hT, hforward⟩ := Rigid.Special.Axis.Plane.extend hgram
  have hadj : ‖T.adjoint‖ ≤ 1 := by
    rwa [← ContinuousLinearMap.star_eq_adjoint, norm_star]
  have hback (j : F) : T.adjoint (b j) = a j := by
    apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ)
    · have hb : ‖b j‖ = ‖a j‖ := by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (b j), norm_eq_sqrt_re_inner (𝕜 := ℂ) (a j), hgram j j]
      exact (T.adjoint.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hadj).trans_eq hb)
    · rw [ContinuousLinearMap.adjoint_inner_left, hforward, hgram, inner_self_eq_norm_sq]
  let e := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)
  let X := e.symm T
  have hX : e X = T := e.apply_symm_apply T
  have hXadj : e Xᴴ = T.adjoint := by
    rw [← Matrix.star_eq_conjTranspose, map_star, hX, ContinuousLinearMap.star_eq_adjoint]
  have columns (M : Matrix I I ℂ) (N R : Matrix I F ℂ)
      (hc : ∀ j, e M (toLp 2 (Nᵀ j)) = toLp 2 (Rᵀ j)) : M * N = R := by
    ext i j
    have hj := hc j
    dsimp only [e] at hj
    rw [Matrix.toEuclideanCLM_toLp] at hj
    exact congrArg (fun z : EuclideanSpace ℂ I => z i) hj
  have hnorm : ‖X‖ ≤ 1 := by
    change ‖e X‖ ≤ 1
    rwa [hX]
  refine ⟨X, hnorm, columns X A B ?_, columns Xᴴ B A ?_⟩
  · intro j
    rw [hX]
    exact hforward j
  · intro j
    rw [hXadj]
    exact hback j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
