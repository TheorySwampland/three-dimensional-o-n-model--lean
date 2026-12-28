module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Test

import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! In the conditional score only the hidden-spin prior is changed.
The same table and independent noise are used for both scores. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics ProbabilityTheory

variable {I : Type} [Fintype I] {Λ : Finset Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : I × Fin 2 → Observable}
    {V : I → Axis → Fin 2 → Observable} {i : I} {b : Axis}

local notation "Noise" => (I × Fin 2 → ℝ)

/-- Updating the same region a second time leaves the conditional prior unchanged. -/
theorem update_stable_ae (Λ : Finset Site) (σ : SpinConfiguration 2) :
    ∀ᵐ τ ∂(updateLaw betaChi Λ σ).toMeasure,
      updateLaw betaChi Λ τ = updateLaw betaChi Λ σ := by
  let H := fillRegion Λ σ
  have hc : Continuous H := continuous_fill Λ σ
  have hp : ∀ᵐ τ ∂(updateLaw betaChi Λ σ).toMeasure, τ ∈ Set.range H := by
    rw [updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map]
    exact ae_map_mem_range (isCompact_range hc).measurableSet hc.measurable.aemeasurable
  filter_upwards [hp] with τ hτ
  obtain ⟨η, rfl⟩ := hτ
  refine ext_of_observe fun A F => ?_
  rw [integral_updateLaw, integral_updateLaw]
  exact resample_fill betaChi Λ (observe F) σ η

def wallScore (Λ : Finset Site) (S : I × Fin 2 → Observable)
    (V : I → Axis → Fin 2 → Observable) (i : I) (b : Axis) : Observable :=
  fun σ => noiseScore (updateLaw betaChi Λ σ) S V i b σ

theorem wallScore_zero (hS : ∀ u, Measurable (S u))
    (hV : ∀ k a j, Measurable (V k a j)) (σ : SpinConfiguration 2)
    (hi : ∀ j, Integrable (V i b j) (updateLaw betaChi Λ σ).toMeasure) :
    Integrable (wallScore Λ S V i b) (updateLaw betaChi Λ σ).toMeasure ∧
    gibbsAverage Λ (wallScore Λ S V i b) σ = 0 := by
  have he : wallScore Λ S V i b =ᵐ[(updateLaw betaChi Λ σ).toMeasure]
      noiseScore (updateLaw betaChi Λ σ) S V i b := by
    filter_upwards [update_stable_ae Λ σ] with τ hτ
    simp only [wallScore, hτ]
  obtain ⟨hj, h0⟩ := noiseScore_zero hS hV hi
  exact ⟨hj.congr he.symm, (integral_congr_ae he).trans h0⟩

theorem noiseScore_measurable (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j)) (i : I) (b : Axis) :
    Measurable (noiseScore ν S V i b) := by
  let Y := fun p : SpinConfiguration 2 × Noise => fun u => S u p.1 + p.2 u
  have hy (u) : Measurable (fun p => Y p u) :=
    ((hS u).comp measurable_fst).add ((measurable_pi_apply u).comp measurable_snd)
  have hm : Measurable (sampledScore ν S V i b) :=
    measurable_posterior_with ν (S := fun _ => S) (y := Y)
      (X := fun p => score S V (Y p) i b) (fun u => (hS u).comp measurable_snd) hy
      (measurable_score_with (S := fun _ => S) (V := fun _ => V)
        (fun u => (hS u).comp measurable_snd)
        (fun k a j => (hV k a j).comp measurable_snd) hy i b)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := Mesh.Grid.noise I)).measurable

theorem wallScore_measurable (Λ : Finset Site)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j)) (i : I) (b : Axis) :
    Measurable (wallScore Λ S V i b) := by
  let Y := fun p : SpinConfiguration 2 × Noise => fun u => S u p.1 + p.2 u
  have hy (u) : Measurable (fun p => Y p u) :=
    ((hS u).comp measurable_fst).add ((measurable_pi_apply u).comp measurable_snd)
  have hl : Measurable (fun p : (SpinConfiguration 2 × Noise) × SpinConfiguration 2 =>
      likelihood S (Y p.1) p.2) := by
    unfold likelihood
    exact ((Finset.measurable_fun_sum _ (fun u _ =>
      (((hy u).comp measurable_fst).sub ((hS u).comp measurable_snd)).pow_const 2)).neg.div_const _).exp
  have hq := measurable_score_with (S := fun _ => S) (V := fun _ => V)
    (fun u => (hS u).comp measurable_snd)
    (fun k a j => (hV k a j).comp measurable_snd) hy i b
  let k : Kernel (SpinConfiguration 2 × Noise) (SpinConfiguration 2) :=
    (specification 2 betaChi Λ).comap Prod.fst measurable_fst
  have hm : Measurable (fun p : SpinConfiguration 2 × Noise =>
      sampledScore (updateLaw betaChi Λ p.1) S V i b p) :=
    ((hq.mul hl).stronglyMeasurable.integral_kernel_prod_right' (κ := k)).measurable.div
      (hl.stronglyMeasurable.integral_kernel_prod_right' (κ := k)).measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := Mesh.Grid.noise I)).measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
