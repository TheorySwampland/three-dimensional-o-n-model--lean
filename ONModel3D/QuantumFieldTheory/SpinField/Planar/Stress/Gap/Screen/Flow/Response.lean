module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Fatou
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Contrast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Free

/-!
# The square of a prediction only uses the difference of phase costs
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics PhaseDiagram
open scoped InnerProductSpace

variable {Λ Ω : Finset Site} {S : Finset LatticeBond} {d : LatticeBond → ℝ} {C : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Central phase difference between two normalized partition functions.
The denominators coincide at zero and the linear terms cancel. -/
def Deficit (Λ : Finset Site) (S : Finset LatticeBond) (d : LatticeBond → ℝ)
    (C : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[≠] (0 : ℝ),
    freeRatio Λ S d t + freeRatio Λ S d (-t) - 2 * alignedRatio Λ S d t ≤ C * t^2

theorem Deficit.square (hc : Deficit Λ S d C) (hC : 0 ≤ C) (hS : S ⊆ incidentBonds Λ)
    (hm : ∀ t, (∫ σ, density Λ S d t σ ∂ν.toMeasure) ≤ freeRatio Λ S d t) :
    (∫ σ, (gibbsAverage Λ (probe S d) σ)^2 ∂ν.toMeasure) ≤ C := by
  refine square_limit (f := fun t σ => contrast Λ S d t σ / t)
    (fun t => (contrast_continuous Λ S d t).div_const t)
    (update_continuous (continuous_probe S d) Λ) (contrast_slope hS d) ?_ hC
  filter_upwards [hc, self_mem_nhdsWithin] with t ht ht'
  have ht₀ : t ≠ 0 := ht'
  simp only [div_pow, integral_div]
  rw [div_le_iff₀ (sq_pos_of_ne_zero ht₀)]
  have hi (s : ℝ) : Integrable (density Λ S d s) ν.toMeasure :=
    (density_continuous Λ S d s).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := integral_mono (g := fun σ => density Λ S d t σ + density Λ S d (-t) σ -
      2 * alignedRatio Λ S d t) (((contrast_continuous Λ S d t).pow 2).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)) (((hi t).fun_add (hi (-t))).sub
      (integrable_const (2 * alignedRatio Λ S d t))) (contrast_sq_le hS d t)
  rw [integral_sub ((hi t).fun_add (hi (-t))) (integrable_const _),
    integral_add (hi t) (hi (-t)), integral_const, probReal_univ, one_smul] at he
  exact he.trans ((sub_le_sub (add_le_add (hm t) (hm (-t))) le_rfl).trans ht)

theorem Deficit.volume (hc : Deficit Λ S d C) (hC : 0 ≤ C)
    (hi : ∀ e ∈ S, e.1 ∈ Λ ∧ target e ∈ Λ) (h : neighborhood Λ ⊆ Ω) :
    (∫ σ, (gibbsAverage Λ (probe S d) σ)^2 ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure) ≤ C := by
  refine hc.square hC (fun e he => mem_incident.mpr (.inl (hi e he).1)) fun t => ?_
  let F : C(SpinConfiguration 2,ℝ) := ⟨_, continuous_ratio S d t⟩
  have hf := integral_resample_of_interior betaChi h 0 (exterior 0) F
  refine le_trans ?_ (freeRatio_mono ((subset_neighborhood Λ).trans h) hi d t)
  exact le_of_eq ((integral_congr_ae (Eventually.of_forall fun τ =>
    integral_updateLaw betaChi Λ τ F)).trans hf.symm)

theorem Deficit.full (hc : Deficit Λ S d C) (hC : 0 ≤ C)
    (hi : ∀ e ∈ S, e.1 ∈ Λ ∧ target e ∈ Λ) (hν : IsFreeBoundaryState betaChi ν) :
    (∫ σ, (gibbsAverage Λ (probe S d) σ)^2 ∂ν.toMeasure) ≤ C := by
  let F : C(SpinConfiguration 2, ℝ) :=
    ⟨_, (update_continuous (continuous_probe S d) Λ).pow 2⟩
  have hs := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  have hh := ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto ν).comp hs
  refine le_of_tendsto hh ?_
  filter_upwards [eventually_subset_box (neighborhood Λ)] with k hk
  exact hc.volume hC hi hk


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
