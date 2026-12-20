module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Preserve

/-! The transverse sign law on a maximizing face. In the proof of
Critical.Replacement.ae_height_zero only the mean in the selected
direction must vanish. This property passes to every absolutely
continuous law on environments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open Filter MeasureTheory Sign
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Replacement (replacement limitLaw plus)

variable {N : ℕ+} {β : ℝ} {e : Fin N} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem IsMaximal.replacement_maximal (hm : IsMaximal β e μ) (hβ : 0 ≤ β)
    (u : Spin N) (hu : u.val e = 0) : IsMaximal β e (replacement u hβ μ) :=
  ⟨Replacement.stationary u hβ hm.stationary,Replacement.gibbs u hβ hm.stationary hm.gibbs,
    magnetization_replacement_maximal e u hu hβ hm.coordinate⟩

theorem IsMaximal.replacement_height_zero (hm : IsMaximal β e μ) (hβ : 0 ≤ β)
    (u : Spin N) (hu : u.val e = 0) : ⟪u.val,magnetization (replacement u hβ μ)⟫_ℝ = 0 := by
  rw [(hm.replacement_maximal hβ u hu).mean,real_inner_smul_right,EuclideanSpace.inner_single_right]
  simp [hu]

theorem IsMaximal.ae_height_zero (hm : IsMaximal β e μ) (hβ : 0 ≤ β)
    (u : Spin N) (hu : u.val e = 0) (hν : ν.toMeasure ≪ μ.toMeasure) (S : Finset Site) :
    ∀ᵐ σ ∂ν.toMeasure, (∫ τ, observe (heightSum u S) τ ∂(limitLaw u β σ).toMeasure) = 0 := by
  let F := observe (heightSum u S)
  have hm' : readings (replacement u hβ μ) F = 0 := by
    rw [readings_heightSum]
    simp only [(translationInvariant_iff _).mp (hm.replacement_maximal hβ u hu).stationary,
      hm.replacement_height_zero hβ u hu,Finset.sum_const_zero]
  rw [readings,Replacement.integral_replacement u hβ μ F.continuous] at hm'
  have hp (σ) : 0 ≤ ∫ τ, F τ ∂(limitLaw u β σ).toMeasure :=
    ge_of_tendsto (Replacement.tendsto_plus u hβ σ F.continuous)
      (Eventually.of_forall fun Λ => Replacement.plus_height_nonneg u hβ Λ S σ)
  exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hp)
    (Replacement.integrable_reading u hβ μ F.continuous)).mp hm').filter_mono
      (Measure.ae_le_iff_absolutelyContinuous.mpr hν)

theorem IsMaximal.tendsto_height (hm : IsMaximal β e μ) (hβ : 0 ≤ β)
    (u : Spin N) (hu : u.val e = 0) (hν : ν.toMeasure ≪ μ.toMeasure) (S : Finset Site) :
    ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun Λ => plus u β Λ (observe (heightSum u S)) σ) atTop (𝓝 0) := by
  filter_upwards [hm.ae_height_zero hβ u hu hν S] with σ hσ
  exact hσ ▸ Replacement.tendsto_plus u hβ σ (observe (heightSum u S)).continuous

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end
