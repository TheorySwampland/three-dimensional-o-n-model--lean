module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
public import ONModel3D.StatisticalMechanics.Specification
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-!
# The prediction as an integral against a finite Gibbs law

The inner Gibbs update preserves the free cube of radius `4n`. Thus
the prediction is Lipschitz in the first absolute moment on that cube,
also for unbounded integrable probes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction NonGaussian Filter MeasureTheory StatisticalMechanics ProbabilityTheory
open scoped Topology

/-- The same external filling and free probability as in `prediction`. -/
def freeCube (n : ℕ) : ProbabilityMeasure (SpinConfiguration 2) :=
  volumeLaw betaChi (box (4 * n)) 0 (exterior 0)

/-- The update of the strict interior of the radius-`n` box. -/
abbrev wallKernel (n : ℕ) := specification 2 betaChi (box (n - 1))

theorem freeCube_interior {r n : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    neighborhood (box r) ⊆ box (4 * n) :=
  (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))

theorem wallKernel_preserves {n : ℕ} (hn : 0 < n) :
    wallKernel n ∘ₘ (freeCube n).toMeasure = (freeCube n).toMeasure := by
  let μ : ProbabilityMeasure (SpinConfiguration 2) :=
    ⟨specification 2 betaChi (box (n - 1)) ∘ₘ (freeCube n).toMeasure, inferInstance⟩
  suffices μ = freeCube n from congrArg ProbabilityMeasure.toMeasure this
  apply ext_of_observe
  intro S F
  have hi : Integrable (observe F)
      (specification 2 betaChi (box (n - 1)) ∘ₘ (freeCube n).toMeasure) :=
    (observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_specification _ _ _ hi).trans ?_
  simp only [integral_updateLaw]
  exact (integral_resample_of_interior betaChi
    (freeCube_interior hn (Nat.sub_le n 1)) 0 (exterior 0) (observe F)).symm

theorem prediction_eq_integral {X : Observable} (hX : Measurable X) (n : ℕ) :
    prediction X n =
      ∫ σ, |∫ τ, X τ ∂wallKernel n σ| ∂(freeCube n).toMeasure := by
  have hm : Measurable (fun σ => |∫ τ, X τ ∂wallKernel n σ|) :=
    continuous_abs.measurable.comp hX.stronglyMeasurable.integral_kernel.measurable
  rw [freeCube, volumeLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill _ _).measurable.aemeasurable hm.aestronglyMeasurable,
    prediction, ← integral_patternLaw]
  refine integral_congr_ae (.of_forall fun η => congrArg abs ?_)
  let σ := fillRegion (box (4 * n)) (exterior (N := 2) 0) η
  change _ = ∫ τ, X τ ∂(updateLaw betaChi (box (n - 1)) σ).toMeasure
  rw [updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill _ _).measurable.aemeasurable hX.aestronglyMeasurable,
    integral_patternLaw]

variable {n : ℕ} {X Y : Observable}

private theorem wall_integrable (hn : 0 < n) (h : Integrable X (freeCube n).toMeasure) :
    Integrable (fun σ => ∫ τ, X τ ∂wallKernel n σ) (freeCube n).toMeasure ∧
      ∀ᵐ σ ∂(freeCube n).toMeasure, Integrable X (wallKernel n σ) := by
  have hi : Integrable X (wallKernel n ∘ₘ (freeCube n).toMeasure) := by
    rw [wallKernel_preserves hn]
    exact h
  rw [Measure.comp_eq_comp_const_apply] at hi
  exact ⟨hi.integral_comp, hi.ae_of_comp⟩

theorem wall_integral (hn : 0 < n) (h : Integrable X (freeCube n).toMeasure) :
    (∫ σ, ∫ τ, X τ ∂wallKernel n σ ∂(freeCube n).toMeasure) =
      ∫ τ, X τ ∂(freeCube n).toMeasure := by
  have hi : Integrable X (wallKernel n ∘ₘ (freeCube n).toMeasure) := by
    rwa [wallKernel_preserves hn]
  have he := integral_specification betaChi (box (n - 1)) (freeCube n) hi
  rw [show _ = (freeCube n).toMeasure from wallKernel_preserves hn] at he
  exact he.symm

theorem prediction_le_integral (hn : 0 < n) (hX : Measurable X)
    (hi : Integrable X (freeCube n).toMeasure) :
    prediction X n ≤ ∫ σ, |X σ| ∂(freeCube n).toMeasure := by
  rw [prediction_eq_integral hX, ← wall_integral hn hi.abs]
  exact integral_mono (wall_integrable hn hi).1.abs (wall_integrable hn hi.abs).1
    (fun _ => abs_integral_le_integral_abs)

/-- Restriction to the finite shell is continuous in the local first
absolute moment. No bound uniform in the support size is needed. -/
theorem prediction_difference_le (hn : 0 < n) (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable X (freeCube n).toMeasure) (hj : Integrable Y (freeCube n).toMeasure) :
    |prediction X n - prediction Y n| ≤ ∫ σ, |X σ - Y σ| ∂(freeCube n).toMeasure := by
  obtain ⟨hi', hi''⟩ := wall_integrable hn hi
  obtain ⟨hj', hj''⟩ := wall_integrable hn hj
  change |_ - _| ≤ ∫ σ, |(X - Y) σ| ∂(freeCube n).toMeasure
  rw [prediction_eq_integral hX, prediction_eq_integral hY,
    ← integral_sub hi'.abs hj'.abs, ← wall_integral hn (hi.sub hj).abs]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hi'.abs.sub hj'.abs).abs (wall_integrable hn (hi.sub hj).abs).1 ?_)
  filter_upwards [hi'', hj''] with σ h₁ h₂
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [← integral_sub' h₁ h₂]
  exact abs_integral_le_integral_abs

theorem prediction_sub_le_of_integrable (hn : 0 < n) (hX : Measurable X) (hY : Measurable Y)
    (hi : Integrable X (freeCube n).toMeasure) (hj : Integrable Y (freeCube n).toMeasure) :
    prediction (X - Y) n ≤ prediction X n + prediction Y n := by
  obtain ⟨hi', hi''⟩ := wall_integrable hn hi
  obtain ⟨hj', hj''⟩ := wall_integrable hn hj
  rw [prediction_eq_integral (hX.sub hY), prediction_eq_integral hX, prediction_eq_integral hY,
    ← integral_add hi'.abs hj'.abs]
  refine integral_mono_ae (wall_integrable hn (hi.sub hj)).1.abs (hi'.abs.add hj'.abs) ?_
  filter_upwards [hi'', hj''] with σ h₁ h₂
  rw [integral_sub' h₁ h₂]
  exact abs_sub _ _

theorem tendsto_prediction_of_L1 {f : ℕ → Observable} (hn : 0 < n)
    (hX : Measurable X) (hi : Integrable X (freeCube n).toMeasure)
    (hf : ∀ i, IsBoundedObservable (f i))
    (ht : Tendsto (fun i => ∫ σ, |f i σ - X σ| ∂(freeCube n).toMeasure) atTop (𝓝 0)) :
    Tendsto (fun i => prediction (f i) n) atTop (𝓝 (prediction X n)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [Real.dist_eq]
  exact prediction_difference_le hn (hf i).1 hX ((hf i).integrable _) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
