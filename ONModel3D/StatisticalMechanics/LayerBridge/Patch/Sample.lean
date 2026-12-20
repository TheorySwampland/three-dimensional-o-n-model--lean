module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Readout
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Test

/-! Read a local spin test from the projected environment and the angles
in its window, os/vector/patch.md, line 56, and bridge.md, lines 85–95. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (Record pr continuous_pr)
open Amplitude (alignedExterior inside updateSample continuous_updateSample)

variable {N : ℕ+} {i j : Fin N} {B D : Finset Site}

def sampleTest (hij : i ≠ j) (B : Finset Site) (H : C(SpinConfiguration N, ℝ))
    (U : Record i j) : C(↥B → Circle, ℝ) :=
  ⟨fun z => H (updateSample hij (alignedExterior hij U) (inside B U) z),
    H.continuous.comp (continuous_updateSample hij (alignedExterior hij U) (inside B U))⟩

theorem continuous_sampleTest (hij : i ≠ j) (B : Finset Site) (H : C(SpinConfiguration N, ℝ)) :
    Continuous (sampleTest hij B H) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hu := continuous_fst (X := Record i j) (Y := ↥B → Circle)
  have he := (Amplitude.continuous_alignedExterior hij).comp hu
  have hp := (Charge.continuous_joined (↥B) hij).comp
    (((Amplitude.continuous_inside i j B).comp hu).prodMk continuous_snd)
  exact H.continuous.comp ((continuous_fillRegion B).comp (he.prodMk hp))

theorem continuous_pull (g : B ⊆ D) : Continuous (pull g) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.eval ((Amplitude.continuous_read g).comp continuous_snd)

theorem continuous_sample_mean (hij : i ≠ j) (β : ℝ) (g : B ⊆ D)
    (H : C(SpinConfiguration N, ℝ)) :
    Continuous (fun σ => alignedMean β D (Amplitude.length (pr i j σ))
      (pull g (sampleTest hij B H (pr i j σ)))) :=
  continuous_alignedMean_param β D ((Amplitude.continuous_length i j).comp (continuous_pr i j))
    ((continuous_pull g).comp ((continuous_sampleTest hij B H).comp (continuous_pr i j)))

theorem pull_sampleTest (hij : i ≠ j) (g : B ⊆ D) (H : C(SpinConfiguration N, ℝ))
    (hH : ∀ σ τ, (∀ x ∈ B, σ x = τ x) → H σ = H τ) (U : Record i j) :
    pull g (sampleTest hij B H U) = sampleTest hij D H U := by
  ext z
  apply hH
  intro x hx
  rw [updateSample, updateSample, fillRegion, fillRegion, dite_eq_left hx, dite_eq_left (g hx)]
  rfl

theorem integral_sampleTest (hij : i ≠ j) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    (g : B ⊆ D) (H : C(SpinConfiguration N, ℝ))
    (hH : ∀ σ τ, (∀ x ∈ B, σ x = τ x) → H σ = H τ) :
    (∫ σ, alignedMean β D (Amplitude.length (pr i j σ))
      (pull g (sampleTest hij B H (pr i j σ))) ∂μ.toMeasure) =
      ∫ σ, H σ ∂(Amplitude.alignedUpdate hij β D μ).toMeasure := by
  rw [Amplitude.integral_alignedUpdate hij β D μ H.continuous]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [pull_sampleTest hij g H hH]
  exact alignedMean_sample hij β D (pr i j σ) H.continuous

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
