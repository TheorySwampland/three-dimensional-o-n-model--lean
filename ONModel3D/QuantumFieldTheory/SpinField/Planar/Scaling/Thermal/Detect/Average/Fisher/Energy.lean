module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Energy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fisher.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Risk
import Mathlib.Tactic.Ring

/-! The information increment of a panel as a difference of posterior energies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five

open Budget.Trial
open Stress.Fixed.Construction.Posterior.Precision
open Shell.Fisher (replaceState)

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (Y : Panel)

variable (β) in
def freshMean (p : Magnetic.Sample) :=
  ∫ w, logPanel β ν X U J D A Y (append X Y.read.toRight (p,w)) ∂White.noise

theorem measurable_freshMean : Measurable (freshMean β ν X U J D A Y) :=
  ((measurable_logPanel ν X U J D A Y).comp
    (append_preserving ν X A Y.read.toRight).measurable).stronglyMeasurable.integral_prod_right'.measurable

variable {U J D A}

theorem sample_energy (J : Finset Site) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (he : Disjoint D Y.read.toRight) (p : Magnetic.Sample) :
    energy (Trial.Magnetic.state β ν X U J D A p) (input X Y) =
      ∫ σ, freshMean β ν X U J D A Y (Shell.Fisher.replaceState (p,σ))
        ∂(Trial.Magnetic.state β ν X U J D A p).toMeasure := by
  let μ := Trial.Magnetic.state β ν X U J D A p
  let K := ↥Y.support × Fin 2
  have hu := continuous_input X Y
  have hn : Measurable fun σ => freshMean β ν X U J D A Y (Shell.Fisher.replaceState (p,σ)) :=
    (measurable_freshMean ν X U J D A Y).comp
      (Shell.Fisher.measurable_replaceState.comp measurable_prodMk_left)
  have hg := measurable_logOutput μ (fun i => (hu i).measurable)
  have hm : Measurable fun σ => ∫ z, logOutput μ (input X Y) (σ,z) ∂Heat.noise K :=
    hg.stronglyMeasurable.integral_prod_right'.measurable
  refine (integral_prod _ (integrable_logOutput μ hu)).trans ?_
  rw [Trial.Magnetic.integral_state ν X U J D A p hm, Trial.Magnetic.integral_state ν X U J D A p hn]
  refine integral_congr_ae (ae_of_all _ fun η =>
    congrArg (Trial.Magnetic.posterior β ν X U J D A p η * ·) ?_)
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
    Magnetic.On U D A (freshMean β ν X U J D A Y) :=
  on_append X Y hy (fun p q hs =>
    logPanel_on ν X J Y hd ha hy p q (fun i hi => hs i (hj hi)))

theorem energy_on (hj : J ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hy : Y.support ⊆ U) (he : Disjoint D Y.read.toRight) :
    Magnetic.On J D A fun p => energy (Trial.Magnetic.state β ν X U J D A p) (input X Y) := by
  intro p q hs hw hb
  have hm (r : Magnetic.Sample) :
      Measurable fun σ => freshMean β ν X U J D A Y (Shell.Fisher.replaceState (r,σ)) :=
    (measurable_freshMean ν X U J D A Y).comp
      (Shell.Fisher.measurable_replaceState.comp measurable_prodMk_left)
  dsimp only
  rw [sample_energy ν X Y J hd ha he, sample_energy ν X Y J hd ha he,
    Trial.Magnetic.integral_state ν X U J D A p (hm p), Trial.Magnetic.integral_state ν X U J D A q (hm q)]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have hv := Shell.Fisher.filled_eq (U := U) hs η
  have ht : Trial.Magnetic.posterior β ν X U J D A p η = Trial.Magnetic.posterior β ν X U J D A q η := by
    rw [Trial.Magnetic.posterior, Trial.Magnetic.posterior, Trial.Magnetic.density_on ν X J hd ha p q hs hw hb]
    exact congrArg (· / _) (Trial.Magnetic.weight_on ν X hd ha _ _ hv hw hb)
  exact congrArg₂ (· * ·) ht (freshMean_on ν X Y hj hd ha hy _ _ hv hw hb)

variable {ν}

theorem energy_data (hν : ResamplesWindow β U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hy : Y.support ⊆ U) (he : Disjoint D Y.read.toRight) :
    let g := fun p => energy (Trial.Magnetic.state β ν X U J D A p) (input X Y)
    Measurable g ∧ Integrable g (Magnetic.law ν X A) ∧
      (∫ p, g p ∂Magnetic.law ν X A) = ∫ p, logPanel β ν X U J D A Y p ∂Magnetic.law ν X A := by
  let f := logPanel β ν X U J D A Y
  have hm : Measurable f := measurable_logPanel ν X U J D A Y
  have hi := logPanel_integrable (β := β) ν X Y J hd ha he
  have hp := append_preserving ν X A Y.read.toRight
  have ht : Integrable (fun q => f (append X Y.read.toRight q))
      ((Magnetic.law ν X A).prod White.noise) := hp.integrable_comp_of_integrable hi
  have hg := measurable_freshMean (β := β) ν X U J D A Y
  have hk := (hg.comp Shell.Fisher.measurable_replaceState).stronglyMeasurable.integral_kernel_prod_right'
    (κ := Trial.Magnetic.stateKernel β ν X U J D A)
  obtain ⟨h₁,h₂⟩ := Shell.Fisher.sample_integral X hν hj hd ha hg
    (freshMean_on ν X Y hj hd ha hy) ht.integral_prod_left
  dsimp only
  simp_rw [sample_energy ν X Y J hd ha he]
  refine ⟨hk.measurable,h₁,h₂.trans ((integral_prod _ ht).symm.trans ?_)⟩
  exact (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ p, f p ∂μ) hp.map_eq)

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy

open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Construction.Posterior.Precision (energy)

variable {ν : Channel.State} {U J P : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    (X : ℝ) (Y : Panel)

theorem cmi_energy (hν : ResamplesWindow β U ν) (hj : J ⊆ U) (hp : P ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hy : Y.support ⊆ U) (he : Disjoint D Y.read.toRight) :
    cmi (localH ν X U) (old (truth P)) (labels (White.labels J D) A) (old Y.read) =
      (∫ p, Stress.Fixed.Construction.Posterior.Precision.energy (Trial.Magnetic.state β ν X U (J ∪ P) D A p) (input X Y) ∂Magnetic.law ν X A) -
        ∫ p, Stress.Fixed.Construction.Posterior.Precision.energy (Trial.Magnetic.state β ν X U J D A p) (input X Y) ∂Magnetic.law ν X A := by
  have ht : Inside U (old Y.read) := by
    rw [inside_old,sites_read]
    exact hy
  have hb : (old (truth P) ∪ labels (White.labels J D) A ∪ old Y.read).toRight ⊆ A := by
    rw [truth_record, add_panel, labels_right]
  have hP := inside_truth.mpr hp
  have hA := inside_record hj hd ha
  rw [local_cmi _ _ hP hA ht, Trial.Magnetic.cmi_log X hν hP hA ht (old_disjoint (truth_read P Y)) hb,
    (energy_data X Y hν (union_subset hj hp) hd ha hy he).2.2,
    (energy_data X Y hν hj hd ha hy he).2.2,
    ← integral_sub (logPanel_integrable ν X Y (J ∪ P) hd ha he)
      (logPanel_integrable ν X Y J hd ha he)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [Real.log_div (Trial.Magnetic.conditional_pos ..).ne' (Trial.Magnetic.conditional_pos ..).ne']
  simp only [truth_record,
    Trial.Magnetic.conditional, add_panel, Trial.Magnetic.likelihood_labels, logPanel]
  ring

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Fisher
end
