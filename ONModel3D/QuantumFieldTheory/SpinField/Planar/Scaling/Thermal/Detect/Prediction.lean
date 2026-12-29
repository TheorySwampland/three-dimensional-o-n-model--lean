module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
public import ONModel3D.StatisticalMechanics.Specification
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! The prediction on a wall is bounded by the first absolute moment on the
free cube, and it is subadditive, at every coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction
open Critical Critical.Interaction NonGaussian Filter MeasureTheory StatisticalMechanics
open ProbabilityTheory
open scoped Topology

variable {β : ℝ}

/-- The update of the strict interior of the radius-`n` box. -/
abbrev wallKernel (β : ℝ) (n : ℕ) := specification 2 β (box (n - 1))

theorem wallKernel_preserves {n : ℕ} (hn : 0 < n) :
    wallKernel β n ∘ₘ (freeCube β n).toMeasure = (freeCube β n).toMeasure := by
  let μ : ProbabilityMeasure (SpinConfiguration 2) :=
    ⟨specification 2 β (box (n - 1)) ∘ₘ (freeCube β n).toMeasure, inferInstance⟩
  suffices μ = freeCube β n from congrArg ProbabilityMeasure.toMeasure this
  apply ext_of_observe
  intro S F
  have hi : Integrable (observe F)
      (specification 2 β (box (n - 1)) ∘ₘ (freeCube β n).toMeasure) :=
    (observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_specification _ _ _ hi).trans ?_
  simp only [integral_updateLaw]
  exact (integral_resample_of_interior β
    (freeCube_interior hn (Nat.sub_le n 1)) 0 (exterior 0) (observe F)).symm

theorem prediction_eq_integral {X : Observable} (_ : Measurable X) (n : ℕ) :
    prediction β X n =
      ∫ σ, |∫ τ, X τ ∂wallKernel β n σ| ∂(freeCube β n).toMeasure :=
  rfl

variable {n : ℕ} {X Y : Observable}

private theorem wall_integrable (hn : 0 < n) (h : Integrable X (freeCube β n).toMeasure) :
    Integrable (fun σ => ∫ τ, X τ ∂wallKernel β n σ) (freeCube β n).toMeasure ∧
      ∀ᵐ σ ∂(freeCube β n).toMeasure, Integrable X (wallKernel β n σ) := by
  have hi : Integrable X (wallKernel β n ∘ₘ (freeCube β n).toMeasure) := by
    rw [wallKernel_preserves hn]
    exact h
  rw [Measure.comp_eq_comp_const_apply] at hi
  exact ⟨hi.integral_comp, hi.ae_of_comp⟩

theorem wall_integral (hn : 0 < n) (h : Integrable X (freeCube β n).toMeasure) :
    (∫ σ, ∫ τ, X τ ∂wallKernel β n σ ∂(freeCube β n).toMeasure) =
      ∫ τ, X τ ∂(freeCube β n).toMeasure := by
  have hi : Integrable X (wallKernel β n ∘ₘ (freeCube β n).toMeasure) := by
    rwa [wallKernel_preserves hn]
  have he := integral_specification β (box (n - 1)) (freeCube β n) hi
  rw [show _ = (freeCube β n).toMeasure from wallKernel_preserves hn] at he
  exact he.symm

theorem prediction_le_integral (hn : 0 < n) (hX : Measurable X)
    (hi : Integrable X (freeCube β n).toMeasure) :
    prediction β X n ≤ ∫ σ, |X σ| ∂(freeCube β n).toMeasure := by
  rw [prediction_eq_integral hX, ← wall_integral hn hi.abs]
  exact integral_mono (wall_integrable hn hi).1.abs (wall_integrable hn hi.abs).1
    (fun _ => abs_integral_le_integral_abs)

/-- Restriction to the finite shell is continuous in the local first
absolute moment. No bound uniform in the support size is needed. -/
theorem prediction_difference_le (hn : 0 < n) (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable X (freeCube β n).toMeasure) (hj : Integrable Y (freeCube β n).toMeasure) :
    |prediction β X n - prediction β Y n| ≤ ∫ σ, |X σ - Y σ| ∂(freeCube β n).toMeasure := by
  obtain ⟨hi', hi''⟩ := wall_integrable hn hi
  obtain ⟨hj', hj''⟩ := wall_integrable hn hj
  change |_ - _| ≤ ∫ σ, |(X - Y) σ| ∂(freeCube β n).toMeasure
  rw [prediction_eq_integral hX, prediction_eq_integral hY,
    ← integral_sub hi'.abs hj'.abs, ← wall_integral hn (hi.sub hj).abs]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hi'.abs.sub hj'.abs).abs (wall_integrable hn (hi.sub hj).abs).1 ?_)
  filter_upwards [hi'', hj''] with σ h₁ h₂
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [← integral_sub' h₁ h₂]
  exact abs_integral_le_integral_abs

theorem prediction_sub_le_of_integrable (hn : 0 < n) (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable X (freeCube β n).toMeasure) (hj : Integrable Y (freeCube β n).toMeasure) :
    prediction β (X - Y) n ≤ prediction β X n + prediction β Y n := by
  obtain ⟨hi', hi''⟩ := wall_integrable hn hi
  obtain ⟨hj', hj''⟩ := wall_integrable hn hj
  rw [prediction_eq_integral (hX.sub hY), prediction_eq_integral hX, prediction_eq_integral hY,
    ← integral_add hi'.abs hj'.abs]
  refine integral_mono_ae (wall_integrable hn (hi.sub hj)).1.abs (hi'.abs.add hj'.abs) ?_
  filter_upwards [hi'', hj''] with σ h₁ h₂
  rw [integral_sub' h₁ h₂]
  exact abs_sub _ _

theorem tendsto_prediction_of_L1 {f : ℕ → Observable} (hn : 0 < n)
    (hX : Measurable X) (hi : Integrable X (freeCube β n).toMeasure)
    (hf : ∀ i, IsBoundedObservable (f i))
    (ht : Tendsto (fun i => ∫ σ, |f i σ - X σ| ∂(freeCube β n).toMeasure) atTop (𝓝 0)) :
    Tendsto (fun i => prediction β (f i) n) atTop (𝓝 (prediction β X n)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [Real.dist_eq]
  exact prediction_difference_le hn (hf i).1 hX ((hf i).integrable _) hi

theorem prediction_add_le {X Y : Observable}
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (n : ℕ) :
    prediction β (X + Y) n ≤ prediction β X n + prediction β Y n := by
  have he σ : gibbsAverage β (box (n-1)) (X + Y) σ =
      gibbsAverage β (box (n-1)) X σ + gibbsAverage β (box (n-1)) Y σ :=
    integral_add (hX.integrable _) (hY.integrable _)
  have hx := (bounded_update (β := β) hX (box (n-1))).integrable (freeCube β n)
  have hy := (bounded_update (β := β) hY (box (n-1))).integrable (freeCube β n)
  unfold prediction
  rw [← integral_add hx.abs hy.abs]
  refine integral_mono ((bounded_update (hX.add hY) _).integrable _).abs (hx.abs.add hy.abs)
    fun σ => ?_
  rw [he]
  exact abs_add_le _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
