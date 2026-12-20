module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Extension of the bounded insertion form from a dense cyclic image,
ising-ii/prism/layer.md, lines 43–59, and sampling.md, lines 18–30.
The bound makes the extension independent of the representatives. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup P] [Module ℝ P] {e : P →ₗ[ℝ] E} {D : P →ₗ[ℝ] P →ₗ[ℝ] ℝ} {K : ℝ}

theorem exists_extension_le (he : DenseRange e) (hK : 0 ≤ K)
    (hD : ∀ p q, ‖D p q‖ ≤ K * ‖e p‖ * ‖e q‖) :
    ∃ A : E →L[ℝ] E →L[ℝ] ℝ, ‖A‖ ≤ K ∧ ∀ p q, A (e p) (e q) = D p q := by
  let T (p : P) := (D p).extendOfNorm e
  have ht (p q : P) : T p (e q) = D p q :=
    LinearMap.extendOfNorm_eq he ⟨K * ‖e p‖, hD p⟩ q
  let B : P →ₗ[ℝ] E →L[ℝ] ℝ :=
    { toFun := T
      map_add' := by
        intro p q
        refine LinearMap.extendOfNorm_unique he _ (hD (p + q)) _ ?_
        ext x
        change T p (e x) + T q (e x) = D (p + q) x
        rw [ht, ht, map_add]
        rfl
      map_smul' := by
        intro c p
        refine LinearMap.extendOfNorm_unique he _ (hD (c • p)) _ ?_
        ext x
        change c • T p (e x) = D (c • p) x
        rw [ht, map_smul]
        rfl }
  have hB (p : P) : ‖B p‖ ≤ K * ‖e p‖ :=
    LinearMap.opNorm_extendOfNorm_le he (mul_nonneg hK (norm_nonneg _)) (hD p)
  refine ⟨B.extendOfNorm e, ?_, fun p q => ?_⟩
  · exact LinearMap.opNorm_extendOfNorm_le (f := B) he hK hB
  rw [LinearMap.extendOfNorm_eq he ⟨K, hB⟩]
  exact ht p q

theorem exists_extension (he : DenseRange e)
    (hD : ∀ p q, ‖D p q‖ ≤ K * ‖e p‖ * ‖e q‖) :
    ∃ A : E →L[ℝ] E →L[ℝ] ℝ, ∀ p q, A (e p) (e q) = D p q := by
  have hb (p q : P) : ‖D p q‖ ≤ |K| * ‖e p‖ * ‖e q‖ :=
    (hD p q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)) (norm_nonneg _))
  obtain ⟨A, _, hA⟩ := exists_extension_le he (abs_nonneg K) hb
  exact ⟨A, hA⟩

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
