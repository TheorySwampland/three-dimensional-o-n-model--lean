module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Mean

/-! Posterior laws of score observables over random boundary data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Axis → Fin 2 → Ω → ℝ} {i : I} {b : Axis}

local notation "Noise" => (I × Fin 2 → ℝ)

variable {U E : Type} [MeasurableSpace U] [MeasurableSpace E]

/-- The observable may depend on the complete observed table. -/
def image (ν : ProbabilityMeasure Ω) (S : I × Fin 2 → Ω → ℝ) (y : Noise)
    (F : Ω → E) : Measure E :=
  (Heat.post ν.toMeasure (table S) 1 y).map F

theorem image_probability (ν : ProbabilityMeasure Ω)
    (hS : ∀ u, Measurable (S u)) (y : Noise) {F : Ω → E} (hF : Measurable F) :
    IsProbabilityMeasure (image ν S y F) := by
  apply (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr
  exact Heat.probability_post ν.toMeasure (measurable_table hS) one_pos y

theorem measurable_image {P : U → ProbabilityMeasure Ω}
    (κ : Kernel U Ω) [IsMarkovKernel κ] (hκ : ∀ u, κ u = (P u).toMeasure)
    (hS : ∀ i, Measurable (S i)) {y : U → Noise} (hy : Measurable y)
    {F : U → Ω → E} (hF : Measurable (Function.uncurry F)) :
    Measurable fun u => image (P u) S (y u) (F u) := by
  let p (q : U × Ω) := Heat.pdf 1 (table S q.2) (y q.1)
  have hp : Measurable p := by
    have hpair : Measurable fun q : U × Ω => (q.2, y q.1) :=
      measurable_snd.prodMk (hy.comp measurable_fst)
    have hh := (Heat.measurable_pdf (measurable_table hS) 1).comp hpair
    exact hh
  let d (u : U) := Heat.density (P u).toMeasure (table S) 1 (y u)
  have hd : Measurable d := by
    have he := (hp.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
    simp only [hκ] at he
    exact he
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hm : Measurable fun q : U × Ω =>
      (Function.uncurry F ⁻¹' s).indicator (fun q => ENNReal.ofReal (p q / d q.1)) q :=
    ((hp.div (hd.comp measurable_fst)).ennreal_ofReal).indicator (hF hs)
  have he := hm.lintegral_kernel_prod_right' (κ := κ)
  simp only [hκ] at he
  have hfu (u : U) : Measurable (F u) := hF.comp measurable_prodMk_left
  simp only [image, Measure.map_apply (hfu _) hs, Heat.post,
    withDensity_apply _ ((hfu _) hs), ← lintegral_indicator ((hfu _) hs)]
  exact he

/-- The one-dimensional conditional law is sufficient for clipping one score. -/
def scoreLaw (ν : ProbabilityMeasure Ω) (S : I × Fin 2 → Ω → ℝ)
    (V : I → Axis → Fin 2 → Ω → ℝ) (i : I) (b : Axis) (p : Ω × Noise) : Measure ℝ :=
  image ν S (output S p) (score S V (output S p) i b)

omit [Fintype I] in
theorem measurable_score (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (y : Noise) (i : I) (b : Axis) : Measurable (score S V y i b) :=
  Finset.measurable_fun_sum _ fun j _ =>
    (measurable_const.sub (hS (i, j))).mul (hV i b j)

theorem scoreLaw_probability (ν : ProbabilityMeasure Ω)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (i : I) (b : Axis) (p : Ω × Noise) :
    IsProbabilityMeasure (scoreLaw ν S V i b p) :=
  image_probability ν hS _ (measurable_score hS hV _ _ _)

theorem measurable_scoreLaw {P : U → ProbabilityMeasure Ω}
    (κ : Kernel U Ω) [IsMarkovKernel κ] (hκ : ∀ u, κ u = (P u).toMeasure)
    (hS : ∀ i, Measurable (S i)) (hV : ∀ i b j, Measurable (V i b j))
    (i : I) (b : Axis) {q : U → Ω × Noise} (hq : Measurable q) :
    Measurable fun u => scoreLaw (P u) S V i b (q u) := by
  have hy : Measurable fun u => output S (q u) := (measurable_output hS).comp hq
  exact measurable_image κ hκ hS hy (F := fun u => score S V (output S (q u)) i b)
    (measurable_score_with (S := fun _ => S) (V := fun _ => V)
      (y := fun u => output S (q u)) (fun k => (hS k).comp measurable_snd)
      (fun k a j => (hV k a j).comp measurable_snd)
      (fun k => (measurable_pi_apply k).comp hy) i b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
