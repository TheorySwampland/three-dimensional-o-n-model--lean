module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Matrix coordinates of a positive contraction -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open scoped Matrix.Norms.L2Operator

/-- An eigenbasis gives norm-preserving matrix coordinates in which a positive
contraction is diagonal with entries in the unit interval. -/
theorem basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] (A : E →L[ℂ] E) (hp : A.IsPositive) (hn : ‖A‖ ≤ 1) :
    ∃ a : Fin (Module.finrank ℂ E) → ℝ, (∀ i, a i ∈ Set.Icc 0 1) ∧
      ∃ Φ : (E →L[ℂ] E) ≃⋆ₐ[ℂ] Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ,
        (∀ X, ‖Φ X‖ = ‖X‖) ∧ Φ A = Matrix.diagonal (fun i => (a i : ℂ)) := by
  let hS := hp.toLinearMap.isSymmetric
  let b := hS.eigenvectorBasis rfl
  let a := hS.eigenvalues rfl
  let μ := Matrix.toEuclideanCLM (n := Fin (Module.finrank ℂ E)) (𝕜 := ℂ)
  let Φ := b.repr.conjStarAlgEquiv.trans μ.symm
  refine ⟨a, ?_, Φ, StarAlgEquiv.norm_map Φ, ?_⟩
  · intro j
    have hpos : 0 ≤ a j := hp.toLinearMap.nonneg_eigenvalues rfl j
    have hev : A (b j) = (a j : ℂ) • b j := hS.apply_eigenvectorBasis rfl j
    refine ⟨hpos, ?_⟩
    calc
      a j = ‖A (b j)‖ := by
        rw [hev, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos, b.norm_eq_one, mul_one]
      _ ≤ ‖A‖ * ‖b j‖ := A.le_opNorm _
      _ = ‖A‖ := by rw [b.norm_eq_one, mul_one]
      _ ≤ 1 := hn
  · apply μ.injective
    change μ (μ.symm (b.repr.conjStarAlgEquiv A)) =
      μ (Matrix.diagonal fun i => (a i : ℂ))
    rw [StarAlgEquiv.apply_symm_apply]
    ext x j
    change b.repr (A (b.repr.symm x)) j =
      (WithLp.ofLp (μ (Matrix.diagonal fun i => (a i : ℂ)) x)) j
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
    have hcoord : b.repr (A (b.repr.symm x)) j =
        (a j : ℂ) * b.repr (b.repr.symm x) j :=
      hS.eigenvectorBasis_apply_self_apply rfl (b.repr.symm x) j
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hcoord

/-- Algebraic polynomial evaluation on a diagonal matrix is entrywise on the diagonal. -/
theorem aeval_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℂ) (P : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal a) P = Matrix.diagonal (fun i => P.eval (a i)) := by
  calc
    _ = Matrix.diagonal (Polynomial.aeval a P) :=
      Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom ℂ) a P
    _ = _ := by
      congr 1
      funext i
      simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
