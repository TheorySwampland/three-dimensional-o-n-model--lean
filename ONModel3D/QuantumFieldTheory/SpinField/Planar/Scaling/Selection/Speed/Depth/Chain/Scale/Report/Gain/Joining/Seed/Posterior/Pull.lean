module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Barrier
public import Mathlib.Probability.Kernel.CondDistrib
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Split

/-! Transport a barrier on a finite tape to the original experiment.
An arbitrary bounded test constant on the fibers of an energy gets
a measurable representative on the energy line via disintegration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior

open MeasureTheory ProbabilityTheory
open Shield.Frontier (Reads Display slice cell)
open Stress.Fixed.Gap.Report (Test)
open scoped Classical ENNReal ProbabilityTheory

variable {Ω U X Y : Type} [MeasurableSpace Ω] [MeasurableSpace U] {μ : Measure Ω}
    {ν : Measure U} {f g : Ω → ℝ} {F G : U → ℝ} {s : Ω → U} {M E : ℝ}

theorem factor [StandardBorelSpace Ω] [IsProbabilityMeasure μ] (hf : Measurable f)
    (h : Reads f g) (hg : Test g M) : ∃ u : ℝ → ℝ, Test u M ∧ g =ᵐ[μ] u ∘ f := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let K := condDistrib id f μ
  have he : ∀ᵐ ω ∂μ, ∀ᵐ y ∂K (f ω), f ω = f y := by
    refine ae_of_ae_map hf.aemeasurable (p := fun t => ∀ᵐ y ∂K t, t = f y) ?_
    refine Measure.ae_ae_of_ae_compProd (p := fun p => p.1 = f p.2) ?_
    unfold K
    rw [compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable]
    exact (ae_map_iff (hf.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (hf.comp measurable_snd))).mpr (.of_forall fun _ => rfl)
  refine ⟨_,hg.averaged K,?_⟩
  filter_upwards [he] with ω hω
  change g ω = ∫ y, g y ∂K (f ω)
  exact Eq.trans (by simp : g ω = ∫ _, g ω ∂K (f ω))
    (integral_congr_ae (hω.mono fun y hy => h ω y hy))

variable [Fintype X] {r : U → X} {p : X → ℝ} {b : X → Y}

theorem pull_display (hs : Measurable s) (hv : μ.map s = ν) (h : Display μ (r ∘ s) p)
    (hr : ∀ t : Set X, MeasurableSet (r ⁻¹' t)) : Display ν r p := by
  refine ⟨hr,fun t => ?_⟩
  have hm : Measurable (fun x => t (r x)) := fun u _ => hr (t ⁻¹' u)
  rw [← hv,integral_map hs.aemeasurable hm.aestronglyMeasurable]
  exact h.law t

theorem pull_slice (hs : Measurable s) (hv : μ.map s = ν) (h : Display ν r p)
    (hm : Measurable G) (he : g =ᵐ[μ] G ∘ s) (b : X → Y) (y : Y) :
    (∫ ω, g ω ∂slice μ (r ∘ s) b y) = ∫ u, G u ∂slice ν r b y := by
  have hc : (slice μ (r ∘ s) b y).map s = slice ν r b y := by
    rw [slice,slice,← hv,Measure.map_smul _ hs.aemeasurable,Measure.restrict_map hs (h.known_cell b y),
      Measure.map_apply hs (h.known_cell b y)]
    rfl
  rw [← hc,integral_map hs.aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae (Measure.ae_smul_measure (ae_restrict_of_ae he) _)

theorem pull [StandardBorelSpace Ω] [IsProbabilityMeasure μ]
    (hs : Measurable s) (hv : μ.map s = ν) (h : Display ν r p)
    (hf : Measurable f) (hF : Measurable F) (he : f =ᵐ[μ] F ∘ s)
    (hb : Barrier ν r p b F E) : Barrier μ (r ∘ s) p b f E := by
  intro g hg M hM ht
  obtain ⟨u,hu,hu'⟩ := factor (μ := μ) hf hg ht
  have hh : g =ᵐ[μ] (u ∘ F) ∘ s := hu'.trans (he.mono fun _ h => congrArg u h)
  simp_rw [pull_slice hs hv h (hu.1.comp hF) hh]
  exact hb _ (fun _ _ h => congrArg u h) M hM (hu.comp hF)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior
end
