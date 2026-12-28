module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Prior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Definition

/-! Subtracting the prediction from exact pins alone can only decrease the squared prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open StatisticalMechanics.LayerBridge.Exterior (read)

variable {K : Type} [Fintype K] {g : K → Observable} {X : Observable}

theorem center_bound (μ : Grid.Law) (hg : ∀ u, Continuous (g u)) (hX : Continuous X) :
    (∫ p, (Posterior.Precision.mean μ g X p - ∫ x, X x ∂μ.toMeasure)^2
      ∂μ.toMeasure.prod (Heat.noise K)) ≤
      ∫ p, Posterior.Precision.mean μ g X p ^ 2 ∂μ.toMeasure.prod (Heat.noise K) := by
  obtain ⟨D,hd⟩ := compact_bound hX
  have hs := fun u => (hg u).measurable
  have hi : Integrable (fun p => Posterior.Precision.mean μ g X p ^ 2) (μ.toMeasure.prod (Heat.noise K)) := by
    refine Integrable.of_bound ((measurable_mean μ hs hX.measurable).pow_const
      2).aestronglyMeasurable (D ^ 2) (.of_forall fun p => ?_)
    have hp := post_probability μ hs (Posterior.Precision.report g p)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_mean (Posterior.Precision.post μ g _) hd) 2
  let M := ∫ x, X x ∂μ.toMeasure
  have hm : Integrable (fun p => 2 * Posterior.Precision.mean μ g X p * M)
      (μ.toMeasure.prod (Heat.noise K)) :=
    ((integrable_mean μ hg hX).const_mul 2).mul_const M
  have hu : Integrable (fun p => Posterior.Precision.mean μ g X p ^ 2 -
      2 * Posterior.Precision.mean μ g X p * M) (μ.toMeasure.prod (Heat.noise K)) := hi.sub hm
  simp_rw [sub_sq]
  rw [integral_add hu (integrable_const (M^2)), integral_sub hi hm,
    integral_mul_const, integral_const_mul, integral_mean μ hg hX,
    integral_const, probReal_univ, one_smul]
  change (∫ p, Posterior.Precision.mean μ g X p ^ 2 ∂μ.toMeasure.prod (Heat.noise K))
    - 2 * M * M + M ^ 2 ≤ _
  nlinarith only [sq_nonneg M]

attribute [local instance] hasSpin

theorem centered_le (μ : Grid.Law) (S : Finset Site)
    (hg : ∀ u, Continuous (g u)) (hX : Continuous X) :
    (∫ e, ∫ p, (Posterior.Precision.mean (Far.prior μ S e) g X p - ∫ x, X x ∂(Far.prior μ S e).toMeasure)^2
      ∂(Far.prior μ S e).toMeasure.prod (Heat.noise K) ∂μ.toMeasure.map (read S)) ≤
      Far.gain μ S g X := by
  let κ : Kernel (Pattern 2 S) (SpinConfiguration 2) :=
    condDistrib id (read S) μ.toMeasure
  have hm : Measurable (fun e => (Far.prior μ S e).toMeasure) := κ.measurable
  have hs := fun u => (hg u).measurable
  have hu := measurable_mean_family (Far.prior μ S) hm (S := fun _ => g) (X := fun _ => X)
    (fun u => (hs u).comp measurable_snd) (hX.measurable.comp measurable_snd)
  have hv := ((hu.pow_const 2).stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ.prod (Kernel.const _ (Heat.noise K)))).measurable
  simp only [Kernel.prod_apply, Kernel.const_apply] at hv
  obtain ⟨D, hd⟩ := compact_bound hX
  refine integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (Integrable.of_bound hv.aestronglyMeasurable (D^2) ?_)
    (.of_forall fun e => center_bound (Far.prior μ S e) hg hX)
  filter_upwards with e
  rw [Real.norm_eq_abs]
  refine abs_mean _ fun p => ?_
  have hp := post_probability (Far.prior μ S e) hs (Posterior.Precision.report g p)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_mean (Posterior.Precision.post (Far.prior μ S e) g _) hd) 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
