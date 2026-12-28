module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Mask

/-! The posterior innovation depends only on the joint law of the target and reporting coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

variable {Ω Γ E K : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace E]
    [Fintype K] {T : K × Fin 2 → Ω → ℝ} {X : Ω → ℝ}

theorem mean_map (μ : ProbabilityMeasure Γ) {f : Γ → Ω} (hf : Measurable f)
    (hT : ∀ u, Measurable (T u)) (hX : Measurable X)
    (p : Sample Γ (K × Fin 2)) :
    mean (μ.map f) T X (Prod.map f id p) =
      mean μ (fun u => T u ∘ f) (X ∘ f) p := by
  let y := Posterior.Precision.report T (Prod.map f id p)
  have hl := Posterior.measurable_likelihood hT y
  change (∫ ω, X ω ∂post (μ.map f) T y) =
    ∫ ω, (X ∘ f) ω ∂post μ (fun u => T u ∘ f) y
  rw [integral_post _ hT, integral_post _ (fun u => (hT u).comp hf),
    Posterior.posterior, Posterior.posterior, ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable (f := fun ω => X ω * Posterior.likelihood T y ω)
      hf (hX.mul hl).stronglyMeasurable,
    integral_map_of_stronglyMeasurable hf hl.stronglyMeasurable]
  rfl

omit [Fintype K] in
theorem masked_measurable (hT : ∀ u, Measurable (T u)) (m : K → Bool) (u) :
    Measurable (reveal T (select m) 0 u) := by
  rw [reveal_zero]
  split
  · exact measurable_const
  exact hT _

theorem change_map (μ : ProbabilityMeasure Γ) {f : Γ → Ω} (hf : Measurable f)
    (hT : ∀ u, Measurable (T u)) (hX : Measurable X) (m : K → Bool) :
    change (μ.map f) T X m = change μ (fun u => T u ∘ f) (X ∘ f) m := by
  have hm : Measurable (fun p => (mean (μ.map f) T X p -
      mean (μ.map f) (reveal T (select m) 0) X p) ^ 2) := ((measurable_mean (μ.map f) hT hX).sub
    (measurable_mean (μ.map f) (masked_measurable hT m) hX)).pow_const 2
  have hp := Measure.map_prod_map μ.toMeasure (Heat.noise (K × Fin 2)) hf measurable_id
  rw [Measure.map_id] at hp
  unfold change
  rw [ProbabilityMeasure.toMeasure_map, hp,
    integral_map_of_stronglyMeasurable (hf.prodMap measurable_id) hm.stronglyMeasurable]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [mean_map μ hf hT hX, mean_map μ hf (masked_measurable hT m) hX]
  rfl

theorem measurable_change (μ : E → ProbabilityMeasure Ω)
    (hμ : Measurable fun p => (μ p).toMeasure) (hT : ∀ u, Measurable (T u)) (hX : Measurable X)
    (m : K → Bool) : Measurable fun p => change (μ p) T X m := by
  let κ : Kernel E Ω := ⟨fun p => (μ p).toMeasure, hμ⟩
  have hk : IsMarkovKernel κ := ⟨fun p => (μ p).property⟩
  have hm {U : K × Fin 2 → Ω → ℝ} (hU : ∀ u, Measurable (U u)) :
      Measurable (fun p : E × Sample Ω (K × Fin 2) => mean (μ p.1) U X p.2) :=
    measurable_mean_family μ hμ (S := fun _ => U) (X := fun _ => X)
      (fun u => (hU u).comp measurable_snd) (hX.comp measurable_snd)
  have hl := (((hm hT).sub (hm (masked_measurable hT m))).pow_const 2).stronglyMeasurable
  have hr := (hl.integral_kernel_prod_right'
    (κ := κ.prod (Kernel.const E (Heat.noise (K × Fin 2))))).measurable
  simp only [Kernel.prod_apply, Kernel.const_apply] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
