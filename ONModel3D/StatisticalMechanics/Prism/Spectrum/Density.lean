module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Extend
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Energy
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.DenseEmbedding

/-! Extension to continuous spectral tests with the original energy
bound, ising-ii/prism/layer.md, lines 43–59, and sampling.md, lines 18–30. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open MeasureTheory

theorem exists_energy_extension (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ]
    (D : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ →ₗ[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ p q, ‖D p q‖ ≤ K * Real.sqrt (energy μ (poly p)) * Real.sqrt (energy μ (poly q))) :
    ∃ A : E →L[ℝ] E →L[ℝ] ℝ, (∀ p q, A (poly p) (poly q) = D p q) ∧
      ∀ f g, ‖A f g‖ ≤ K * Real.sqrt (energy μ f) * Real.sqrt (energy μ g) := by
  let M := Real.sqrt (μ.real Set.univ)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have h (f : E) : Real.sqrt (energy μ f) ≤ M * ‖f‖ := by
    refine (Real.sqrt_le_sqrt (energy_le μ f)).trans_eq ?_
    rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq (norm_nonneg _)]
  have hb (p q : Polynomial ℝ) : ‖D p q‖ ≤ K * M * M * ‖poly p‖ * ‖poly q‖ := by
    refine (hD p q).trans ((mul_le_mul (mul_le_mul_of_nonneg_left (h _) hK) (h _)
      (Real.sqrt_nonneg _) (mul_nonneg hK (mul_nonneg hM (norm_nonneg _)))).trans_eq ?_)
    ac_rfl
  obtain ⟨A, hA⟩ := exists_extension denseRange_poly hb
  refine ⟨A, hA, fun f g => ?_⟩
  refine denseRange_poly.induction_on₂
    (p := fun f g => ‖A f g‖ ≤ K * Real.sqrt (energy μ f) * Real.sqrt (energy μ g)) ?_ ?_ f g
  · have hc : Continuous (fun z : E × E => A z.1 z.2) :=
      (A.continuous.comp continuous_fst).clm_apply continuous_snd
    have he := (continuous_energy μ).sqrt
    exact isClosed_le hc.norm
      ((continuous_const.mul (he.comp continuous_fst)).mul (he.comp continuous_snd))
  · intro p q
    rw [hA]
    exact hD p q

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
