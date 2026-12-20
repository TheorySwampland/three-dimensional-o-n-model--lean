module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Reference
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Exterior
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Row
import Mathlib.MeasureTheory.Integral.Prod

/-! Uniform comparison of a finite projected angular update with the
independent row prior, os/vector/bridge.md, lines 61 and 69. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory PhaseDiagram

private theorem integral_ratio_bounds {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    (p q : C(X, ℝ)) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ F : C(X, ℝ), (∀ x, 0 ≤ F x) →
      c * (∫ x, F x * q x ∂ρ) ≤ (∫ x, F x * p x ∂ρ) ∧
      (∫ x, F x * p x ∂ρ) ≤ C * (∫ x, F x * q x ∂ρ) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure ρ
  have hd : Continuous (fun x => p x / q x) :=
    p.continuous.div q.continuous (fun x => (hq x).ne')
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hd.continuousOn
  obtain ⟨v, _, hv⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hd.continuousOn
  refine ⟨_, _, div_pos (hp u) (hq u), div_pos (hp v) (hq v), fun F hF => ?_⟩
  have hi (w : C(X, ℝ)) : Integrable (fun x => F x * w x) ρ :=
    (F.continuous.mul w.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_const_mul, ← integral_const_mul]
  constructor
  · refine integral_mono ((hi q).const_mul _) (hi p) fun x => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (hq x)).mp (hu (Set.mem_univ x))) (hF x)
  · refine integral_mono (hi p) ((hi q).const_mul _) fun x => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hq x)).mp (hv (Set.mem_univ x))) (hF x)

namespace AngleLaw

variable {N : ℕ+} {i j : Fin N} {D B : Finset Site} {β : ℝ}
  {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem row_bounds (P : AngleLaw i j D) (hij : i ≠ j) (hg : IsGibbsState β μ) (g : B ⊆ D) :
    ∃ c C : ℝ, 0 < c ∧ ∀ F : C(Pattern N B, ℝ), (∀ x, 0 ≤ F x) →
      c * (∫ x, F x ∂reference N B) ≤ (∫ x, F x ∂(rowLaw B (P.update hij μ)).toMeasure) ∧
      (∫ x, F x ∂(rowLaw B (P.update hij μ)).toMeasure) ≤ C * (∫ x, F x ∂reference N B) := by
  let ρ := μ.toMeasure.prod (XY.product (↥D))
  let q : C(SpinConfiguration N × (↥D → Circle), ℝ) :=
    ⟨_, continuous_conditionalDensity_apply hij β D⟩
  obtain ⟨a, A, ha, hA, hratio⟩ := integral_ratio_bounds ρ P.jointDensity q P.jointDensity_pos
    (fun w => conditionalDensity_pos hij β D w.1 w.2)
  obtain ⟨b, B', hb, _, hprior⟩ := integral_ratio_bounds (reference N B)
    (windowDensity N B (β, μ)) 1 (windowDensity_pos β μ) (fun _ => zero_lt_one)
  refine ⟨a * b, A * B', mul_pos ha hb, fun F hF => ?_⟩
  let G := (observe F).comp (assemble hij D)
  have hd : ∀ σ τ, (∀ x ∈ D, σ x = τ x) → observe F σ = observe F τ :=
    fun _ _ he => congrArg F (funext fun x => he x.val (g x.property))
  have hi (w : C(SpinConfiguration N × (↥D → Circle), ℝ)) :
      Integrable (fun t => G t * w t) ρ :=
    (G.continuous.mul w.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hup : (∫ x, F x ∂(rowLaw B (P.update hij μ)).toMeasure) =
      ∫ t, G t * P.jointDensity t ∂ρ := by
    rw [integral_rowLaw]
    exact (P.integral_update hij μ (observe F)).trans (integral_prod _ (hi P.jointDensity)).symm
  have horig : (∫ x, F x * windowDensity N B (β, μ) x ∂reference N B) =
      ∫ t, G t * q t ∂ρ := by
    rw [← integral_rowLaw_marginal B hg, integral_rowLaw]
    exact (integral_conditionalDensity hij hg D (observe F) hd).trans (integral_prod _ (hi q)).symm
  have h₁ := hratio G (fun t => hF _)
  have h₂ := hprior F hF
  simp only [ContinuousMap.one_apply, mul_one, horig] at h₂
  rw [hup, mul_assoc, mul_assoc A]
  exact ⟨(mul_le_mul_of_nonneg_left h₂.1 ha.le).trans h₁.1,
    h₁.2.trans (mul_le_mul_of_nonneg_left h₂.2 hA.le)⟩

end AngleLaw
end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
