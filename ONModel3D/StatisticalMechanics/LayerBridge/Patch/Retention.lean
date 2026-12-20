module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Vanishing
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.AlignedLimit
import ONModel3D.StatisticalMechanics.PhaseDiagram.ZeroMagnetization

/-! Stationary retention of aligned bounds and the two-color positive
boundary error, os/vector/patch.md, lines 18 and 49–56. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude (axis)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem retains {i j : Fin N} (hij : i ≠ j) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) : Hidden.Retains hij β μ μ := by
  obtain ⟨ν, ht', hg', _, hr⟩ := Hidden.exists_retaining hij ht hg
  have he : ν = μ := (stationary_unique_iff_zero hβ).mpr hm ⟨ht',hg'⟩ ⟨ht,hg⟩
  exact he ▸ hr

def eta (i j : Fin N) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) (h : ℕ) : ℝ :=
  ∫ σ, localMag (axis i) β h 0 σ + localMag (axis j) β h 0 σ ∂μ.toMeasure

theorem eta_nonneg (i j : Fin N) (hβ : 0 ≤ β)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (h : ℕ) : 0 ≤ eta i j β μ h :=
  integral_nonneg fun σ => add_nonneg (localMag_nonneg (axis i) hβ h 0 σ)
    (localMag_nonneg (axis j) hβ h 0 σ)

private theorem integral_colors (i j : Fin N) (β : ℝ)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (h : ℕ) (x : Site) :
    (∫ σ, localMag (axis i) β h x σ + localMag (axis j) β h x σ ∂μ.toMeasure) =
      (∫ σ, localMag (axis i) β h x σ ∂μ.toMeasure) +
        ∫ σ, localMag (axis j) β h x σ ∂μ.toMeasure :=
  integral_add
    ((continuous_localMag (axis i) β h x).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_localMag (axis j) β h x).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem tendsto_eta (i j : Fin N) (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    Tendsto (eta i j β μ) atTop (𝓝 0) := by
  have hl := (tendsto_localMag hβ hm ht hg (axis i) 0).add
    (tendsto_localMag hβ hm ht hg (axis j) 0)
  rw [add_zero] at hl
  exact hl.congr' (Eventually.of_forall fun h => (integral_colors i j β μ h 0).symm)

theorem eta_eq (i j : Fin N) (β : ℝ) (ht : IsTranslationInvariant μ) (h : ℕ) (x : Site) :
    eta i j β μ h =
      ∫ σ, localMag (axis i) β h x σ + localMag (axis j) β h x σ ∂μ.toMeasure := by
  rw [eta, integral_colors, integral_colors _ _ _ _ _ x,
    integral_localMag_eq ht _ _ _ x, integral_localMag_eq ht _ _ _ x]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
end
