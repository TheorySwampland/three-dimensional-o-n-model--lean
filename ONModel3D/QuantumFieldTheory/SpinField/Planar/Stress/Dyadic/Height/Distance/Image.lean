module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Exterior

/-! # Posterior laws with a varying signal and velocity

The public parameters may contain arbitrary private heights. Both the
signals and the observations depend measurably on these parameters.
The prior can also depend on the realization of the outside spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open scoped ENNReal

open StatisticalMechanics.FixedCenter.Five

variable {I U Ω E : Type} [Fintype I] [MeasurableSpace U]
    [MeasurableSpace Ω] [MeasurableSpace E]
    {P : U → ProbabilityMeasure Ω}
    {S : U → I × Fin 2 → Ω → ℝ}
    {V : U → I → Axis → Fin 2 → Ω → ℝ}

theorem image_measurable (κ : Kernel U Ω) [IsMarkovKernel κ]
    (hκ : ∀ u, κ u = (P u).toMeasure)
    (hS : ∀ i, Measurable fun p : U × Ω => S p.1 i p.2)
    {y : U → I × Fin 2 → ℝ} (hy : Measurable y)
    {F : U → Ω → E} (hF : Measurable (Function.uncurry F)) :
    Measurable fun u => image (P u) (S u) (y u) (F u) := by
  let f (p : U × Ω) := Heat.pdf 1 (table (S p.1) p.2) (y p.1)
  have hf : Measurable f := by
    have ht : Measurable fun p : U × Ω => table (S p.1) p.2 := Measurable.of_eval hS
    have hp : Measurable (fun p : U × Ω => (p,y p.1)) :=
      measurable_id.prodMk (hy.comp measurable_fst)
    have he := (Heat.measurable_pdf ht 1).comp hp
    exact he
  let d (u : U) := Heat.density (P u).toMeasure (table (S u)) 1 (y u)
  have hd : Measurable d := by
    have hm := (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
    simp only [hκ] at hm
    exact hm
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hm : Measurable fun p : U × Ω =>
      (Function.uncurry F ⁻¹' s).indicator (fun p => ENNReal.ofReal (f p / d p.1)) p :=
    ((hf.div (hd.comp measurable_fst)).ennreal_ofReal).indicator (hF hs)
  have he := hm.lintegral_kernel_prod_right' (κ := κ)
  simp only [hκ] at he
  have hfu (u : U) : Measurable (F u) := hF.comp measurable_prodMk_left
  simp only [image,Measure.map_apply (hfu _) hs,Heat.post,
    withDensity_apply _ ((hfu _) hs),← lintegral_indicator ((hfu _) hs)]
  exact he

theorem score_measurable (κ : Kernel U Ω) [IsMarkovKernel κ]
    (hκ : ∀ u, κ u = (P u).toMeasure)
    (hS : ∀ i, Measurable fun p : U × Ω => S p.1 i p.2)
    (hV : ∀ i b j, Measurable fun p : U × Ω => V p.1 i b j p.2)
    (i : I) (b : Axis) {q : U → Ω × (I × Fin 2 → ℝ)} (hq : Measurable q) :
    Measurable fun u => scoreLaw (P u) (S u) (V u) i b (q u) := by
  have hy : Measurable fun u => output (S u) (q u) := Measurable.of_eval fun c =>
    ((hS c).comp (measurable_id.prodMk hq.fst)).add ((measurable_pi_apply c).comp hq.snd)
  exact image_measurable κ hκ hS hy (F := fun u => score (S u) (V u) (output (S u) (q u)) i b)
    (measurable_score_with (y := fun u => output (S u) (q u))
      hS hV (fun c => (measurable_pi_apply c).comp hy) i b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance
end
