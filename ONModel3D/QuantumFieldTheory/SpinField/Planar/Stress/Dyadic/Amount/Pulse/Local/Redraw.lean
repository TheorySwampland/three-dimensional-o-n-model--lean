module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Tower

/-! A Gibbs redraw conditioned on the joint report preserves the law of configuration and report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open LayerBridge.Surface

variable (c : Site) (L : ℕ) {I : Type} [Fintype I]
    (S : I × Fin 2 → Observable) (hS : ∀ u, Measurable (S u))
    (v : Site) (J : Finset Site)

def redraw (Λ : Finset Site) : Kernel (Raw I) (SpinConfiguration 2) where
  toFun p := (conditioned S hS p.2 Λ p.1).toMeasure
  measurable' := by
    have hm := measurable_image (P := fun p : Raw I => updateLaw betaChi Λ p.1)
      ((specification 2 betaChi Λ).comap Prod.fst measurable_fst)
      (fun _ => rfl) hS measurable_snd (F := fun _ => id) measurable_snd
    simp only [image,Measure.map_id] at hm
    exact hm

instance redraw_markov (Λ : Finset Site) : IsMarkovKernel (redraw S hS Λ) :=
  ⟨fun p => (conditioned S hS p.2 Λ p.1).property⟩

theorem redraw_integral {Λ : Finset Site} {ν : Grid.Law} (hu : Updates betaChi Λ ν)
    {F : Raw I → ℝ} (hF : Measurable F) (hb : ∀ p, |F p| ≤ 1) :
    (∫ p, ∫ τ, F (τ,output S p) ∂(conditioned S hS (output S p) Λ p.1).toMeasure
        ∂ν.toMeasure.prod (Grid.noise I)) =
    ∫ p, F (p.1,output S p) ∂ν.toMeasure.prod (Grid.noise I) := by
  let G (p : Raw I) := ∫ τ, F (τ,p.2) ∂redraw S hS Λ p
  have hg : Measurable G := by
    have hm : Measurable fun p : Raw I × SpinConfiguration 2 => F (p.2,p.1.2) :=
      hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := redraw S hS Λ)).measurable

  have test (y : I × Fin 2 → ℝ) : Gap.Report.Test (fun σ => F (σ,y)) 1 :=
    ⟨hF.comp measurable_prodMk_right,fun _ => hb _⟩
  have hbg (p : Raw I) : |G p| ≤ 1 := (test p.2).mean (conditioned S hS p.2 Λ p.1)
  have hi (f : Raw I → ℝ) (hf : Measurable f) (hf' : ∀ p, |f p| ≤ 1) :
      Integrable (fun p => f (p.1,output S p)) (ν.toMeasure.prod (Grid.noise I)) :=
    .of_bound (hf.comp (measurable_fst.prodMk (measurable_output hS))).aestronglyMeasurable
      1 (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hf' _)
  refine (integral_sample (ν := ν) hS hg (hi G hg hbg)).2.symm.trans
    (Eq.trans ?_ (integral_sample (ν := ν) hS hF (hi F hF hb)).2)
  refine integral_congr_ae (.of_forall fun p => ?_)
  rw [Posterior.sample,Posterior.sample,posterior_eq_integral ν hS,posterior_eq_integral ν hS]
  exact conditioned.updates S hS (output S p) hu (test _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
