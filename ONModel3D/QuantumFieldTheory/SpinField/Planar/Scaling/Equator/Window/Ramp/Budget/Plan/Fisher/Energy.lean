module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.ReadRisk
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Risk

/-! # Gaussian output energy conditional on the old table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open NonGaussian (betaChi)
open Budget.Trial
open Stress.Fixed.Construction.Posterior.Precision
open Shell.Fisher (replaceState)

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (Y : Panel)

def freshMean (p : Magnetic.Sample) :=
  ∫ w, logPanel ν X U J D A Y (append X Y.read.toRight (p,w)) ∂White.noise

theorem measurable_freshMean : Measurable (freshMean ν X U J D A Y) :=
  ((measurable_logPanel ν X U J D A Y).comp
    (append_preserving ν X A Y.read.toRight).measurable).stronglyMeasurable.integral_prod_right'.measurable

variable {U J D A}

theorem sample_energy (J : Finset Site) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (he : Disjoint D Y.read.toRight) (p : Magnetic.Sample) :
    energy (Magnetic.state ν X U J D A p) (input X Y) =
      ∫ σ, freshMean ν X U J D A Y (replaceState (p,σ))
        ∂(Magnetic.state ν X U J D A p).toMeasure := by
  let μ := Magnetic.state ν X U J D A p
  let K := ↥Y.support × Fin 2
  have hu := continuous_input X Y
  have hn : Measurable fun σ => freshMean ν X U J D A Y (replaceState (p,σ)) :=
    (measurable_freshMean ν X U J D A Y).comp
      (Shell.Fisher.measurable_replaceState.comp measurable_prodMk_left)
  have hg := measurable_logOutput μ (fun i => (hu i).measurable)
  have hm : Measurable fun σ => ∫ z, logOutput μ (input X Y) (σ,z) ∂Heat.noise K :=
    hg.stronglyMeasurable.integral_prod_right'.measurable
  refine (integral_prod _ (integrable_logOutput μ hu)).trans ?_
  rw [Magnetic.integral_state ν X U J D A p hm, Magnetic.integral_state ν X U J D A p hn]
  refine integral_congr_ae (ae_of_all _ fun η =>
    congrArg (Magnetic.posterior ν X U J D A p η * ·) ?_)
  let σ := fillRegion (U \ J) p.1.1 η
  have hz : Measurable (fun z => logOutput μ (input X Y) (σ,z)) := hg.comp measurable_prodMk_left
  rw [← (panel_preserving Y).map_eq,
    integral_map (panel_preserving Y).measurable.aemeasurable hz.aestronglyMeasurable]
  have hs (ξ) : fillRegion (U \ J) p.1.1 ξ = fillRegion (U \ J) σ ξ := by
    funext i
    by_cases hi : i ∈ U \ J <;> simp only [σ, fillRegion, hi, ↓reduceDIte]
  have hj (i) (hi : i ∈ J) : p.1.1 i = σ i := by simp [σ, fillRegion, hi]
  exact integral_congr_ae (ae_of_all _ fun w => (fresh_log ν X Y hd ha he p σ hs hj w).symm)

theorem freshMean_on (hj : J ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hy : Y.support ⊆ U) :
    Magnetic.On U D A (freshMean ν X U J D A Y) :=
  on_append X Y hy (fun p q hs =>
    logPanel_on ν X J Y hd ha hy p q (fun i hi => hs i (hj hi)))

theorem energy_on (hj : J ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hy : Y.support ⊆ U) (he : Disjoint D Y.read.toRight) :
    Magnetic.On J D A fun p => energy (Magnetic.state ν X U J D A p) (input X Y) := by
  intro p q hs hw hb
  have hm (r : Magnetic.Sample) :
      Measurable fun σ => freshMean ν X U J D A Y (replaceState (r,σ)) :=
    (measurable_freshMean ν X U J D A Y).comp
      (Shell.Fisher.measurable_replaceState.comp measurable_prodMk_left)
  dsimp only
  rw [sample_energy ν X Y J hd ha he, sample_energy ν X Y J hd ha he,
    Magnetic.integral_state ν X U J D A p (hm p), Magnetic.integral_state ν X U J D A q (hm q)]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have hv := Shell.Fisher.filled_eq (U := U) hs η
  have ht : Magnetic.posterior ν X U J D A p η = Magnetic.posterior ν X U J D A q η := by
    rw [Magnetic.posterior, Magnetic.posterior, Magnetic.density_on ν X J hd ha p q hs hw hb]
    exact congrArg (· / _) (Magnetic.weight_on ν X hd ha _ _ hv hw hb)
  exact congrArg₂ (· * ·) ht (freshMean_on ν X Y hj hd ha hy _ _ hv hw hb)

variable {ν}

theorem energy_data (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hy : Y.support ⊆ U) (he : Disjoint D Y.read.toRight) :
    let g := fun p => energy (Magnetic.state ν X U J D A p) (input X Y)
    Measurable g ∧ Integrable g (Magnetic.law ν X A) ∧
      (∫ p, g p ∂Magnetic.law ν X A) = ∫ p, logPanel ν X U J D A Y p ∂Magnetic.law ν X A := by
  let f := logPanel ν X U J D A Y
  have hm : Measurable f := measurable_logPanel ν X U J D A Y
  have hi := logPanel_integrable ν X Y J hd ha he
  have hp := append_preserving ν X A Y.read.toRight
  have ht : Integrable (fun q => f (append X Y.read.toRight q))
      ((Magnetic.law ν X A).prod White.noise) := hp.integrable_comp_of_integrable hi
  have hg := measurable_freshMean ν X U J D A Y
  have hk := (hg.comp Shell.Fisher.measurable_replaceState).stronglyMeasurable.integral_kernel_prod_right'
    (κ := Magnetic.stateKernel ν X U J D A)
  obtain ⟨h₁,h₂⟩ := Shell.Fisher.sample_integral X hν hj hd ha hg
    (freshMean_on ν X Y hj hd ha hy) ht.integral_prod_left
  dsimp only
  simp_rw [sample_energy ν X Y J hd ha he]
  refine ⟨hk.measurable,h₁,h₂.trans ((integral_prod _ ht).symm.trans ?_)⟩
  exact (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ p, f p ∂μ) hp.map_eq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher
end
