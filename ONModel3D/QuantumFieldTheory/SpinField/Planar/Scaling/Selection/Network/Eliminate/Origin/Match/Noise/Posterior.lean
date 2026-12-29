module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Match

/-! Identify the analytic Gaussian posterior with the conditional endpoint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Noise

open MeasureTheory ProbabilityTheory Filter
open StatisticalMechanics.FixedCenter.Five
open Stress.Fixed.Construction.Posterior.Precision
open Stress.Fixed.Gap.Report (Test)
open scoped ENNReal ProbabilityTheory

variable {Ω K Z : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [Fintype K] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  {S : K → Ω → ℝ}

/-- Gaussian posterior at each output, before taking any conditional version. -/
def posterior (μ : ProbabilityMeasure Ω) (hS : ∀ k, Continuous (S k)) :
    Kernel (K → ℝ) Ω :=
  ⟨fun y => (posteriorLaw μ hS y).toMeasure,measurable_posteriorLaw μ hS⟩

instance posterior_markov (μ : ProbabilityMeasure Ω) (hS : ∀ k, Continuous (S k)) :
    IsMarkovKernel (posterior μ hS) :=
  ⟨fun y => (posteriorLaw μ hS y).property⟩

private theorem measure_ext {E : Type} [MeasurableSpace E]
    {P Q : Measure E} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ F : E → ℝ, Test F 1 → (∫ z, F z ∂P) = ∫ z, F z ∂Q) : P = Q := by
  refine Measure.ext fun s hs => ?_
  rw [← ofReal_measureReal (measure_ne_top P s),← ofReal_measureReal (measure_ne_top Q s),
    ← integral_indicator_one hs,← integral_indicator_one hs]
  apply congrArg ENNReal.ofReal
  exact h _ ⟨measurable_one.indicator hs,fun _ => by
    simp only [Set.indicator]
    split <;> simp⟩

theorem conditional (μ : ProbabilityMeasure Ω) (hS : ∀ k, Continuous (S k))
    {X : Ω → Z} (hX : Measurable X) :
    condDistrib (X ∘ Prod.fst) (report S) (μ.toMeasure.prod (Heat.noise K)) =ᵐ[
      (μ.toMeasure.prod (Heat.noise K)).map (report S)] (posterior μ hS).map X := by
  let P := μ.toMeasure.prod (Heat.noise K)
  have hs := fun k => (hS k).measurable
  have hr := measurable_report hs
  have hx : Measurable (X ∘ (Prod.fst : Ω × (K → ℝ) → Ω)) := hX.comp measurable_fst
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hr hx
  let j (p : Ω × (K → ℝ)) := (report S p, X p.1)
  have hj : Measurable j := hr.prodMk hx
  let κ := (posterior μ hS).map X
  have h₁ : IsProbabilityMeasure (P.map j) :=
    (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).mpr inferInstance
  have h₂ : IsProbabilityMeasure (P.map (report S)) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  change P.map j = P.map (report S) ⊗ₘ κ
  apply measure_ext
  intro F hF
  let f (p : Ω × (K → ℝ)) := F (p.2,X p.1)
  have hf : Measurable f := hF.1.comp (measurable_snd.prodMk hx)
  have ht : Test (fun p => f (p.1,report S p)) 1 :=
    ⟨hf.comp (measurable_fst.prodMk hr),fun p => hF.2 (j p)⟩
  let H (y : K → ℝ) := ∫ x, F (y,x) ∂κ y
  have hH : Measurable H := (hF.1.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  rw [integral_map_of_stronglyMeasurable hj hF.1.stronglyMeasurable,
    Measure.integral_compProd (hF.integrable _)]
  change (∫ p, f (p.1,report S p) ∂P) = ∫ y, H y ∂P.map (report S)
  rw [integral_map_of_stronglyMeasurable hr hH.stronglyMeasurable]
  refine (exchange (μ := μ) hs hf (ht.integrable P)).trans
    (integral_congr_ae (.of_forall fun p => ?_))
  dsimp only [H,κ]
  rw [Kernel.map_apply _ hX]
  exact (integral_map_of_stronglyMeasurable hX (f := fun x => F (report S p,x))
    (hF.1.comp (measurable_prodMk_left (x := report S p))).stronglyMeasurable).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Noise
