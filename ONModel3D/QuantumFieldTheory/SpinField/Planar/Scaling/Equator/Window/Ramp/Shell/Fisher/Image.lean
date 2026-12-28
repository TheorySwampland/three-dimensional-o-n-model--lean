module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Square

/-! Pull the observation and the target back through a measurable
map. In particular the hidden coordinates suffice to compute the
prediction risk for a posterior on spin configurations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory StatisticalMechanics.FixedCenter.Five
open Stress.Fixed.Construction.Posterior.Precision

variable {Ω E K : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype K]
    (μ : ProbabilityMeasure E) {f : E → Ω} {S : K → Ω → ℝ} {X : Ω → ℝ}

theorem mean_image (hf : Measurable f) (hs : ∀ j, Measurable (S j)) (hx : Measurable X)
    (p : Sample E K) :
    mean (μ.map f) S X (Prod.map f id p) =
      mean μ (fun j => S j ∘ f) (X ∘ f) p := by
  have hm := measurable_signal hs
  have hn := measurable_signal (fun j => (hs j).comp hf)
  have ht := Heat.measurable_pdf_left hm 1 (report S (Prod.map f id p))
  rw [mean,mean, Heat.integral_post _ hm zero_lt_one,Heat.integral_post _ hn zero_lt_one,
    ProbabilityMeasure.toMeasure_map,Heat.density,Heat.density,
    integral_map (f := fun x => X x * Heat.pdf 1 (signal S x) (report S (Prod.map f id p)))
      hf.aemeasurable (hx.mul ht).aestronglyMeasurable,
    integral_map hf.aemeasurable ht.aestronglyMeasurable]
  rfl

theorem risk_image (hf : Measurable f) (hs : ∀ j, Measurable (S j)) (hx : Measurable X) :
    risk (μ.map f) S X = risk μ (fun j => S j ∘ f) (X ∘ f) := by
  have hp := Measure.map_prod_map μ.toMeasure (Heat.noise K) hf measurable_id
  rw [Measure.map_id] at hp
  have hm := measurable_cov (μ.map f) hs hx hx
  rw [risk,risk,ProbabilityMeasure.toMeasure_map,hp,
    integral_map (hf.prodMap measurable_id).aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [cov,mean_image μ hf hs (hx.mul hx),mean_image μ hf hs hx]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
