module

public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Sign
public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Direction

/-! The positive-boundary signs along an axis orthogonal to the field
have zero mean height in almost every environment. The replacement law is
a stationary Gibbs state in the field, so its magnetization has no
component along this axis. The property depends on the absolute heights
only and passes to any law with the same environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β h : ℝ} {e u : Spin N}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem magnetization_orthogonal (hh : 0 < h) (ht : IsTranslationInvariant μ)
    (hμ : IsFieldGibbs β e h μ) (hu : ⟪e.val,u.val⟫_ℝ = 0) :
    ⟪u.val,magnetization μ⟫_ℝ = 0 := by
  rw [magnetization_direction hh ht hμ,real_inner_smul_right,real_inner_comm e.val,hu,mul_zero]

theorem ae_height_zero (hβ : 0 ≤ β) (hh : 0 < h) (ht : IsTranslationInvariant μ)
    (hμ : IsFieldGibbs β e h μ) (hu : ⟪e.val,u.val⟫_ℝ = 0) (S : Finset Site) :
    ∀ᵐ σ ∂μ.toMeasure,
      (∫ τ, observe (Sign.heightSum u S) τ ∂(limitLaw u β σ).toMeasure) = 0 := by
  let F := observe (Sign.heightSum u S)
  have hs := stationary u hβ ht
  have hm : readings (replacement u hβ μ) F = 0 := by
    rw [Sign.readings_heightSum]
    simp only [(translationInvariant_iff _).mp hs,
      magnetization_orthogonal hh hs (fieldGibbs_replacement hβ ht hμ hu) hu,
      Finset.sum_const_zero]
  rw [readings,integral_replacement u hβ μ F.continuous] at hm
  have hp (σ) : 0 ≤ ∫ τ, F τ ∂(limitLaw u β σ).toMeasure :=
    ge_of_tendsto (tendsto_plus u hβ σ F.continuous)
      (Eventually.of_forall fun Λ => plus_height_nonneg u hβ Λ S σ)
  exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hp)
    (integrable_reading u hβ μ F.continuous)).mp hm

theorem ae_height_transfer (hβ : 0 ≤ β) (S : Finset Site)
    (he : ν.map (positive u) = μ.map (positive u))
    (hz : ∀ᵐ σ ∂μ.toMeasure,
      (∫ τ, observe (Sign.heightSum u S) τ ∂(limitLaw u β σ).toMeasure) = 0) :
    ∀ᵐ σ ∂ν.toMeasure,
      (∫ τ, observe (Sign.heightSum u S) τ ∂(limitLaw u β σ).toMeasure) = 0 := by
  let G (σ : SpinConfiguration N) :=
    ∫ τ, observe (Sign.heightSum u S) τ ∂(limitLaw u β σ).toMeasure
  have hG : MeasurableSet {σ | G σ = 0} :=
    measurableSet_eq_fun (measurable_reading u hβ (observe (Sign.heightSum u S)).continuous)
      measurable_const
  have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      (∀ᵐ σ ∂(ρ.map (positive u)).toMeasure, G σ = 0) ↔ ∀ᵐ σ ∂ρ.toMeasure, G σ = 0 := by
    rw [ProbabilityMeasure.toMeasure_map,
      ae_map_iff (continuous_positive u).measurable.aemeasurable hG]
    simp only [G,limitLaw_positive]
  exact (hi ν).mp (he ▸ (hi μ).mpr hz)

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
end
