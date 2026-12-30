module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Prediction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Risk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fisher.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Sample

/-! The posterior risk after adding a Gaussian panel with fresh labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Budget.Trial
open Stress.Fixed.Construction.Posterior.Precision

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) {f : Channel.Field → ℝ}

theorem measurable_error (hf : Measurable f) :
    Measurable fun p : Magnetic.Sample => (f p.1.1 -
      ∫ σ, f σ ∂(Trial.Magnetic.state β ν X U J D A p).toMeasure) ^ 2 := by
  have hm := hf.stronglyMeasurable.integral_kernel (κ := Trial.Magnetic.stateKernel β ν X U J D A)
  exact ((hf.comp measurable_fst.fst).sub hm.measurable).pow_const _

theorem integrable_error (hf : Continuous f) :
    Integrable (fun p => (f p.1.1 -
      ∫ σ, f σ ∂(Trial.Magnetic.state β ν X U J D A p).toMeasure) ^ 2) (Magnetic.law ν X A) := by
  obtain ⟨B, hb⟩ := compact_bound hf
  exact Integrable.of_bound (measurable_error ν X U J D A hf.measurable).aestronglyMeasurable
    ((B + B) ^ 2) (.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
        (hb p.1.1) (abs_mean (Trial.Magnetic.state β ν X U J D A p).toMeasure hb))) _)

variable {U D A}

theorem mean_on (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hf : Measurable f) (hl : DependsOn f (U : Set Site)) :
    Magnetic.On J D A (fun p => ∫ σ, f σ ∂(Trial.Magnetic.state β ν X U J D A p).toMeasure) := by
  intro p q h₁ h₂ h₃
  dsimp only
  rw [Trial.Magnetic.state_average ν X U J D A p hf, Trial.Magnetic.state_average ν X U J D A q hf,
    Trial.Magnetic.density_on ν X J hd ha p q h₁ h₂ h₃]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun η => ?_))
  have he : ∀ i ∈ U, fillRegion (U \ J) p.1.1 η i = fillRegion (U \ J) q.1.1 η i := by
    intro i hi
    by_cases h : i ∈ J
    · simp [fillRegion, h, h₁ i h]
    · simp [fillRegion, hi, h]
  exact congrArg₂ (· * ·) (Trial.Magnetic.weight_on ν X hd ha
    (Magnetic.fill (U \ J) (p,η)) (Magnetic.fill (U \ J) (q,η)) he h₂ h₃) (hl he)

theorem error_on (hj : J ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hf : Measurable f) (hl : DependsOn f (U : Set Site)) :
    Magnetic.On U D A (fun p => (f p.1.1 -
      ∫ σ, f σ ∂(Trial.Magnetic.state β ν X U J D A p).toMeasure) ^ 2) := by
  intro p q h₁ h₂ h₃
  dsimp only
  exact congrArg (· ^ 2) (congrArg₂ (· - ·) (hl h₁)
    (mean_on ν X J hd ha hf hl p q (fun i hi => h₁ i (hj hi)) h₂ h₃))

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five

open Budget.Trial
open Stress.Fixed.Construction.Posterior
open Shell.Fisher (replaceState square)

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (Y : Panel) {f : Channel.Field → ℝ}

private theorem square_update (hd : Disjoint D Y.read.toRight) (hf : Measurable f)
    (p : Magnetic.Sample) (η : Pattern 2 (U \ J)) (w : Noise) :
    let σ := fillRegion (U \ J) p.1.1 η
    let q := append X Y.read.toRight (Shell.Fisher.replaceState (p,σ),w)
    Shell.Fisher.square (Trial.Magnetic.state β ν X U J D A p) (input X Y) f (σ,White.panel Y w) =
      (f q.1.1 - ∫ τ, f τ ∂(Trial.Magnetic.state β ν X U J (D ∪ Y.read.toRight) A q).toMeasure) ^ 2 := by
  intro σ q
  have hs (ξ) : fillRegion (U \ J) p.1.1 ξ = fillRegion (U \ J) q.1.1 ξ := by
    change _ = fillRegion (U \ J) σ ξ
    funext i
    by_cases hi : i ∈ U \ J <;> simp only [σ, fillRegion, hi, ↓reduceDIte]
  have hw (j) (hj : j ∈ D) : p.1.2 j = q.1.2 j := by
    simp only [q, append, refresh, renew, ite_eq_right (disjoint_left.mp hd hj)]
    rfl
  rw [updated_mean ν X U J Y A hd p q hs hw rfl hf, panel_report]
  rfl

private theorem risk_sample (hd : Disjoint D Y.read.toRight) (hf : Continuous f)
    (p : Magnetic.Sample) :
    Precision.risk (Trial.Magnetic.state β ν X U J D A p) (input X Y) f =
      ∫ σ, ∫ w, (let q := append X Y.read.toRight (Shell.Fisher.replaceState (p,σ),w)
        (f q.1.1 - ∫ τ, f τ ∂(Trial.Magnetic.state β ν X U J (D ∪ Y.read.toRight) A q).toMeasure) ^ 2)
        ∂White.noise ∂(Trial.Magnetic.state β ν X U J D A p).toMeasure := by
  let μ := Trial.Magnetic.state β ν X U J D A p
  let K := ↥Y.support × Fin 2
  let g := fun q : Magnetic.Sample => (f q.1.1 -
      ∫ τ, f τ ∂(Trial.Magnetic.state β ν X U J (D ∪ Y.read.toRight) A q).toMeasure) ^ 2
  have hg : Measurable g := measurable_error ν X U J _ A hf.measurable
  have hsq : Measurable (Shell.Fisher.square μ (input X Y) f) :=
    ((hf.measurable.comp measurable_fst).sub
      (Precision.measurable_mean μ (fun i => (continuous_input X Y i).measurable)
        hf.measurable)).pow_const _
  have hq : Measurable (fun z : Channel.Field × Noise =>
      g (append X Y.read.toRight (Shell.Fisher.replaceState (p,z.1),z.2))) :=
    hg.comp ((append_preserving ν X A _).measurable.comp
      ((Shell.Fisher.measurable_replaceState.comp
        (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
  have hn : Measurable fun σ => ∫ w, g (append X Y.read.toRight (Shell.Fisher.replaceState (p,σ),w))
      ∂White.noise := hq.stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable fun σ => ∫ z, Shell.Fisher.square μ (input X Y) f (σ,z) ∂Heat.noise K :=
    hsq.stronglyMeasurable.integral_prod_right'.measurable
  have hr := Shell.Fisher.projection μ μ (continuous_input X Y) hf
  simp [Shell.Fisher.gain] at hr
  refine hr.symm.trans ((integral_prod _
    (Shell.Fisher.square_integrable μ μ (continuous_input X Y) hf)).trans ?_)
  rw [Trial.Magnetic.integral_state ν X U J D A p hm, Trial.Magnetic.integral_state ν X U J D A p hn]
  refine integral_congr_ae (ae_of_all _ fun η => congrArg (Trial.Magnetic.posterior β ν X U J D A p η * ·) ?_)
  have hz : Measurable (fun z => Shell.Fisher.square μ (input X Y) f (fillRegion (U \ J) p.1.1 η,z)) :=
    hsq.comp measurable_prodMk_left
  rw [← (panel_preserving Y).map_eq, integral_map (panel_preserving Y).measurable.aemeasurable
    hz.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun w => square_update ν X U J D A Y hd hf.measurable p η w)

variable {ν U J D A}

theorem risk_eq_disjoint (hν : ResamplesWindow β U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hy : Y.support ⊆ U)
    (he : Disjoint D Y.read.toRight) (hf : Continuous f) (hl : DependsOn f (U : Set Site)) :
    (∫ p, Precision.risk (Trial.Magnetic.state β ν X U J D A p) (input X Y) f ∂Magnetic.law ν X A) =
      ∫ p, (f p.1.1 - ∫ σ, f σ ∂(Trial.Magnetic.state β ν X U J (D ∪ Y.read.toRight) A p).toMeasure) ^ 2
        ∂Magnetic.law ν X A := by
  let g := fun p : Magnetic.Sample => (f p.1.1 -
      ∫ τ, f τ ∂(Trial.Magnetic.state β ν X U J (D ∪ Y.read.toRight) A p).toMeasure) ^ 2
  have hd' (j) (hh : j ∈ D ∪ Y.read.toRight) : j.1 ∈ U :=
    (mem_union.mp hh).elim (hd j) fun h => hy (site_mem h)
  have hg : Measurable g := measurable_error ν X U J _ A hf.measurable
  have hi : Integrable g (Magnetic.law ν X A) := integrable_error ν X U J _ A hf
  have hm := append_preserving ν X A Y.read.toRight
  have hs : Integrable (fun q => g (append X Y.read.toRight q))
      ((Magnetic.law ν X A).prod White.noise) := hm.integrable_comp_of_integrable hi
  have ho : Magnetic.On U (D ∪ Y.read.toRight) A g := error_on ν X J hj hd' ha hf.measurable hl
  have hh := (Shell.Fisher.sample_integral X hν hj hd ha
    (hg.comp hm.measurable).stronglyMeasurable.integral_prod_right'.measurable
    (on_append X Y hy ho) hs.integral_prod_left).2
  refine (integral_congr_ae (ae_of_all _ fun p => risk_sample ν X U J D A Y he hf p)).trans
    (hh.trans ((integral_prod _ hs).symm.trans ?_))
  exact (integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ p, g p ∂μ) hm.map_eq)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Fisher
end
