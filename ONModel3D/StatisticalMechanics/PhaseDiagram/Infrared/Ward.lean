module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.WardSource
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.WardVariation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.PlaneGeneratorAxis

/-! The finite-source Ward lower bound. The first estimate retains the
expected nearest-neighbour bond form. The second uses the unit length of
each spin and applies to every contractive infinitesimal rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem integral_product_sq_le (μ : ProbabilityMeasure (SpinConfiguration N))
    {F G : SpinConfiguration N → ℝ} (hF : Continuous F) (hG : Continuous G) :
    (∫ σ, F σ * G σ ∂μ.toMeasure)^2 ≤
      (∫ σ, G σ ^ 2 ∂μ.toMeasure) * (∫ σ, F σ ^ 2 ∂μ.toMeasure) := by
  let L := ContinuousMap.toLp (E := ℝ) 2 μ.toMeasure ℝ
  have h := real_inner_mul_inner_self_le (L ⟨G,hG⟩) (L ⟨F,hF⟩)
  simpa only [L,MeasureTheory.ContinuousMap.inner_toLp,starRingEnd_apply,star_trivial,
    ContinuousMap.coe_mk, sq] using h

theorem ward_identity (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (B : Generator N) (a : Site →₀ ℝ) (f : Source N) :
    (∑ x ∈ f.support, a x * ⟪f x,B.op (magnetization μ)⟫_ℝ) =
      β * ∫ σ, centered μ f σ * score B a σ ∂μ.toMeasure := by
  rw [← integral_changeSource ht B a f]
  exact gibbs_variation hg B a (continuous_centered μ f) (continuous_changeSource B a f)
    (hasDerivAt_centered μ B a f)

theorem ward_bond_bound (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (B : Generator N) (a : Site →₀ ℝ) (f : Source N) :
    (∑ x ∈ f.support, a x * ⟪f x,B.op (magnetization μ)⟫_ℝ)^2 ≤
      β * (∫ σ, response B a σ ∂μ.toMeasure) * ∫ σ, centered μ f σ ^ 2 ∂μ.toMeasure := by
  rw [ward_identity ht hg B a f,integral_response hg,mul_pow]
  refine (mul_le_mul_of_nonneg_left
    (integral_product_sq_le μ (continuous_centered μ f) (continuous_score B a))
    (sq_nonneg β)).trans_eq ?_
  ring

theorem response_le (B : Generator N) (hc : ∀ x, ‖B.op x‖ ≤ ‖x‖)
    (a : Site →₀ ℝ) (σ : SpinConfiguration N) : response B a σ ≤ stiffness a := by
  refine Finset.sum_le_sum fun e _ => mul_le_of_le_one_right (sq_nonneg _) ?_
  refine (real_inner_le_norm _ _).trans ?_
  exact (mul_le_mul (hc _) (hc _) (norm_nonneg _) (norm_nonneg _)).trans (by simp)

theorem ward_bound (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (hβ : 0 ≤ β)
    (B : Generator N) (hc : ∀ x, ‖B.op x‖ ≤ ‖x‖) (a : Site →₀ ℝ) (f : Source N) :
    (∑ x ∈ f.support, a x * ⟪f x,B.op (magnetization μ)⟫_ℝ)^2 ≤
      β * stiffness a * ∫ σ, centered μ f σ ^ 2 ∂μ.toMeasure := by
  refine (ward_bond_bound ht hg B a f).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hβ)
      (integral_nonneg fun _ => sq_nonneg _))
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono ((continuous_response B a).integrable_of_hasCompactSupport
      (μ := μ.toMeasure) (.of_compactSpace _)) (integrable_const _) (response_le B hc a)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
