module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Readout
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Cost
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Vanishing

/-! The two local magnetizations depend only on the sampled squares and
the projected environment, os/vector/patch.md, lines 43–49. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Sign (Assignment)
open Activation (Record)
open Amplitude (axis height_axis coordinate value alignedExterior inside updateSample direction
  profile_nonneg length_nonneg)

variable {N : ℕ+} {i j : Fin N} {D : Finset Site}

private theorem localMag_of_value {u : Site → ℝ} (hu : 0 ≤ u) {σ : SpinConfiguration N}
    {b : Assignment D} (he : coordinate i σ = value u b) (β : ℝ) (h : ℕ) (x : Site) :
    localMag (axis i) β h x σ = plus β (cell h x) u x := by
  apply plus_congr
  intro y _
  rw [height_axis]
  change |coordinate i σ y| = u y
  rw [he, value, abs_mul, Replacement.abs_signAt, mul_one, abs_of_nonneg (hu y)]

private theorem sample_cost (hij : i ≠ j) (β : ℝ) (U : Record i j) {h : ℕ} {x : Site}
    (g : cell h x ⊆ D) (t : ↥D → unitInterval) (b c : Assignment D) :
    let σ := updateSample hij (alignedExterior hij U) (inside D U) (direction t b c)
    localMag (axis i) β h x σ + localMag (axis j) β h x σ =
      cost β (cell h x) (Amplitude.length U) x (Amplitude.read g t) := by
  have hi := Amplitude.first_sample hij (alignedExterior hij U) (inside D U) t b c
  have hj := Amplitude.second_sample hij (alignedExterior hij U) (inside D U) t b c
  rw [Amplitude.extend_inside, Amplitude.coordinate_aligned_first] at hi
  rw [Amplitude.extend_inside, Amplitude.coordinate_aligned_second] at hj
  rw [cost_eq g β (Amplitude.length U) (Amplitude.length U) 0 x t]
  exact congrArg₂ (· + ·)
    (localMag_of_value (profile_nonneg (length_nonneg U) (length_nonneg U) t) hi β h x)
    (localMag_of_value (profile_nonneg (length_nonneg U) le_rfl _) hj β h x)

theorem integral_cost_record (hij : i ≠ j) (β : ℝ) (U : Record i j) {h : ℕ} {x : Site}
    (g : cell h x ⊆ D) :
    (∫ t, cost β (cell h x) (Amplitude.length U) x (Amplitude.read g t)
      ∂(squareLaw β D (Amplitude.length U)).toMeasure) =
      Amplitude.regenerate hij β D U (alignedExterior hij U) (fun σ =>
        localMag (axis i) β h x σ + localMag (axis j) β h x σ) := by
  have hc := (continuous_localMag (axis i) β h x).fun_add (continuous_localMag (axis j) β h x)
  rw [← alignedMean_sample hij β D U hc, alignedMean]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [angular, mean, ContinuousMap.coe_mk, Function.comp_apply, sample_cost hij β U g,
    ← Finset.mul_sum, Amplitude.sum_prob, mul_one]

theorem integral_cost (hij : i ≠ j) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N))
    {h : ℕ} {x : Site} (g : cell h x ⊆ D) :
    (∫ σ, (∫ t, cost β (cell h x) (Amplitude.length (Activation.pr i j σ)) x
      (Amplitude.read g t) ∂(squareLaw β D (Amplitude.length (Activation.pr i j σ))).toMeasure)
        ∂μ.toMeasure) =
      ∫ σ, localMag (axis i) β h x σ + localMag (axis j) β h x σ
        ∂(Amplitude.alignedUpdate hij β D μ).toMeasure := by
  have hc := (continuous_localMag (axis i) β h x).fun_add (continuous_localMag (axis j) β h x)
  rw [Amplitude.integral_alignedUpdate hij β D μ hc]
  exact integral_congr_ae (ae_of_all _ fun σ => integral_cost_record hij β (Activation.pr i j σ) g)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
