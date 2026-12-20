module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Residual

/-! Stationary replacement preserves the full DLR law. A bounded
shift of either sign of the residual is nonnegative, so first-order
insertions transfer through the surface comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY.Current (Packing packing)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

namespace SurfaceBound

theorem residual_mean_le (hs : SurfaceBound ν μ) (ht : IsTranslationInvariant ν)
    (hμ : IsGibbsState β μ) (Λ : Finset Site) {S : Finset Site}
    (F : C(Pattern N S,ℝ)) (c : ℝ) :
    c * (∫ σ, residual β Λ F σ ∂ν.toMeasure) ≤ 0 := by
  let Z := residual β Λ F
  let b := |c| * ‖Z‖
  let D (σ : SpinConfiguration N) := b + c * Z σ
  have hc : Continuous D := continuous_const.add (continuous_const.mul Z.continuous)
  have hp (σ) : 0 ≤ D σ := by
    have h : |c * Z σ| ≤ b := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using Z.norm_coe_le_norm σ) (abs_nonneg c)
    exact neg_le_iff_add_nonneg'.mp (neg_le.mp ((neg_le_abs _).trans h))
  have hd : DependsOn D (window Λ S : Set Site) :=
    fun _ _ he => congrArg (fun z => b + c * z) (residual_depends β Λ F he)
  let P := packing (window Λ S)
  have hh := hs.integral_le ht hc hp hd P (show 0 ≤ b by unfold b; positivity)
    (fun n J => (packed_product hμ Λ F P n b c J).le)
  have hi := Z.continuous.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  unfold D at hh
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul] at hh
  change c * (∫ σ, Z σ ∂ν.toMeasure) ≤ 0
  linarith only [hh]

/-- The comparison law need not be stationary. Stationarity is needed
only for the law being proved Gibbs. -/
theorem gibbs (hs : SurfaceBound ν μ) (ht : IsTranslationInvariant ν)
    (hμ : IsGibbsState β μ) : IsGibbsState β ν := by
  rw [isGibbsState_iff]
  intro Λ S F
  have hz : (∫ σ, residual β Λ F σ ∂ν.toMeasure) = 0 := by
    linarith only [hs.residual_mean_le ht hμ Λ F 1,hs.residual_mean_le ht hμ Λ F (-1)]
  change (∫ σ, observe F σ - resample β Λ (observe F) σ ∂ν.toMeasure) = 0 at hz
  rw [integral_sub ((observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_resample β Λ (observe F)).integrable_of_hasCompactSupport (.of_compactSpace _))]
    at hz
  exact sub_eq_zero.mp hz

end SurfaceBound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
