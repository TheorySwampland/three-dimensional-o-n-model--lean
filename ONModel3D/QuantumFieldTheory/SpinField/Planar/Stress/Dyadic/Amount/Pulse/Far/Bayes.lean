module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Pins
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Evidence

/-! # An independent exterior report cannot recover additional interior information -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

open Posterior (likelihood likelihood_pos likelihood_le_one measurable_likelihood)
open Posterior.Precision
open LayerBridge.Surface (Updates)
open scoped ProbabilityTheory

variable {I : Type} [Fintype I] {g : I → Observable}
    {μ : Grid.Law} {X : Observable} {U Λ S : Finset Site}

private theorem replace (hu : Updates betaChi U μ) (hX : IsBoundedObservable X)
    (hg : ∀ i, Continuous (g i)) (hd : ∀ i, DependsOn (g i) (U : Set Site)ᶜ)
    (p : Sample (SpinConfiguration 2) I) :
    Posterior.Precision.mean μ g X p = Posterior.Precision.mean μ g (gibbsAverage U X) p := by
  let y := Posterior.Precision.report g p
  have hm := fun i => (hg i).measurable
  have hl : IsBoundedObservable (likelihood g y) :=
    ⟨measurable_likelihood hm y, 1, fun x =>
      (abs_of_pos (likelihood_pos g y x)).trans_le (likelihood_le_one g y x)⟩
  have he (σ : SpinConfiguration 2) (η : Pattern 2 U) :
      likelihood g y (fillRegion U σ η) = likelihood g y σ := by
    have hs (i) : g i (fillRegion U σ η) = g i σ :=
      hd i fun _ hx => dite_eq_right hx
    simp only [likelihood, hs]
  change (∫ σ, X σ ∂Posterior.Precision.post μ g y) = ∫ σ, gibbsAverage U X σ ∂Posterior.Precision.post μ g y
  rw [Posterior.Precision.integral_post μ hm,Posterior.Precision.integral_post μ hm]
  unfold Posterior.posterior
  apply congrArg (· / _)
  refine (hu.integral ((hX.mul hl).integrable μ)).trans ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change gibbsAverage U (fun τ => X τ * likelihood g y τ) σ =
    gibbsAverage U X σ * likelihood g y σ
  simp only [gibbsAverage_finite hX.1, gibbsAverage_finite (hX.mul hl).1,
    ← integral_patternLaw, he, integral_mul_const]

private theorem update_continuous (U : Finset Site) (hX : Continuous X) :
    Continuous (gibbsAverage U X) := by
  let F : C(SpinConfiguration 2,ℝ) := ⟨X,hX⟩
  change Continuous (fun σ => ∫ τ, F τ ∂(updateLaw betaChi U σ).toMeasure)
  simp only [integral_updateLaw]
  exact continuous_resample betaChi U F

private theorem conditional_bound (hu : Updates betaChi U μ) (hX : Continuous X)
    (hg : ∀ i, Continuous (g i)) (hd : ∀ i, DependsOn (g i) (U : Set Site)ᶜ) :
    (∫ p, Posterior.Precision.mean μ g X p ^ 2 ∂μ.toMeasure.prod (Heat.noise I)) ≤
      ∫ σ, (gibbsAverage U X σ)^2 ∂μ.toMeasure := by
  let Y := gibbsAverage U X
  have hy := update_continuous U hX
  have hy₂ : Continuous (fun σ => (Y σ)^2) := hy.pow 2
  refine le_trans ?_ (integral_mean μ hg hy₂).le
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    (integrable_mean μ hg hy₂) (.of_forall fun p => ?_)
  change Posterior.Precision.mean μ g X p ^ 2 ≤ _
  rw [replace hu (.of_continuous hX) hg hd p]
  have hp := post_probability μ (fun i => (hg i).measurable) (Posterior.Precision.report g p)
  let π : Grid.Law := ⟨Posterior.Precision.post μ g (Posterior.Precision.report g p),hp⟩
  exact Grid.sq_average_le (P := π.toMeasure) ((IsBoundedObservable.of_continuous hy).integrable π)
    ((IsBoundedObservable.of_continuous hy₂).integrable π)

local instance spinBayesNonempty : Nonempty (Spin 2) := ⟨exterior 0 0⟩

private theorem prior_integral (μ : Grid.Law) (S : Finset Site)
    (hX : Integrable X μ.toMeasure) :
    Integrable (fun e => ∫ σ, X σ ∂(prior μ S e).toMeasure) (μ.toMeasure.map (read S)) ∧
      (∫ e, ∫ σ, X σ ∂(prior μ S e).toMeasure ∂μ.toMeasure.map (read S)) =
        ∫ σ, X σ ∂μ.toMeasure := by
  have hm := (continuous_read (N := 2) S).measurable
  have he : condDistrib id (read S) μ.toMeasure ∘ₘ μ.toMeasure.map (read S) = μ.toMeasure :=
    (condDistrib_comp_map hm.aemeasurable measurable_id.aemeasurable).trans Measure.map_id
  have hi : Integrable X (condDistrib id (read S) μ.toMeasure ∘ₘ μ.toMeasure.map (read S)) :=
    he.symm ▸ hX
  rw [Measure.comp_eq_comp_const_apply] at hi he
  exact ⟨hi.integral_comp,(Kernel.integral_comp hi).symm.trans (by rw [he])⟩

/-- Conditional Jensen after resampling a strictly interior block. -/
theorem gain_le (hi : neighborhood U ⊆ Λ) (hs : Disjoint S U)
    (hX : Continuous X) (hg : ∀ i, Continuous (g i))
    (hd : ∀ i, DependsOn (g i) (U : Set Site)ᶜ) :
    gain (law Λ) S g X ≤ ∫ σ, gibbsAverage U X σ ^ 2 ∂(law Λ).toMeasure := by
  have hY := IsBoundedObservable.of_continuous (update_continuous U hX)
  obtain ⟨hi',he⟩ := prior_integral (law Λ) S ((Grid.bounded_sq hY).integrable _)
  rw [← he]
  refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    hi' ?_
  filter_upwards [pin_invariant hi hs] with e h
  exact conditional_bound (μ := prior (law Λ) S e) h hX hg hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far
end
