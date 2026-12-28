module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Update

/-! # The Fisher risk on the true mixed sample

Resample the hidden spins given the old true, Gaussian and magnetic
records. Then draw fresh noises at the panel labels. The two operations
preserve the law of the prediction error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open NonGaussian (betaChi)
open Budget.Trial
open Stress.Fixed.Construction.Posterior
open Shell.Fisher (replaceState square)

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (Y : Panel) {f : Channel.Field → ℝ}

theorem integrable_risk (hf : Continuous f) :
    Integrable (fun p => Precision.risk (Magnetic.state ν X U J D A p) (input X Y) f)
      (Magnetic.law ν X A) :=
  Shell.Fisher.risk_integrable ⟨Magnetic.law ν X A, inferInstance⟩
    (Magnetic.state ν X U J D A) (Magnetic.state_measurable ..) (continuous_input X Y) hf

private theorem square_update (hd : Disjoint D Y.read.toRight) (hf : Measurable f)
    (p : Magnetic.Sample) (η : Pattern 2 (U \ J)) (w : Noise) :
    let σ := fillRegion (U \ J) p.1.1 η
    let q := append X Y.read.toRight (replaceState (p,σ),w)
    square (Magnetic.state ν X U J D A p) (input X Y) f (σ,White.panel Y w) =
      (f q.1.1 - ∫ τ, f τ ∂(Magnetic.state ν X U J (D ∪ Y.read.toRight) A q).toMeasure) ^ 2 := by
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
    Precision.risk (Magnetic.state ν X U J D A p) (input X Y) f =
      ∫ σ, ∫ w, (let q := append X Y.read.toRight (replaceState (p,σ),w)
        (f q.1.1 - ∫ τ, f τ ∂(Magnetic.state ν X U J (D ∪ Y.read.toRight) A q).toMeasure) ^ 2)
        ∂White.noise ∂(Magnetic.state ν X U J D A p).toMeasure := by
  let μ := Magnetic.state ν X U J D A p
  let K := ↥Y.support × Fin 2
  let g := fun q : Magnetic.Sample => (f q.1.1 -
      ∫ τ, f τ ∂(Magnetic.state ν X U J (D ∪ Y.read.toRight) A q).toMeasure) ^ 2
  have hg : Measurable g := measurable_error ν X U J _ A hf.measurable
  have hsq : Measurable (square μ (input X Y) f) :=
    ((hf.measurable.comp measurable_fst).sub
      (Precision.measurable_mean μ (fun i => (continuous_input X Y i).measurable)
        hf.measurable)).pow_const _
  have hq : Measurable (fun z : Channel.Field × Noise =>
      g (append X Y.read.toRight (replaceState (p,z.1),z.2))) :=
    hg.comp ((append_preserving ν X A _).measurable.comp
      ((Shell.Fisher.measurable_replaceState.comp
        (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
  have hn : Measurable fun σ => ∫ w, g (append X Y.read.toRight (replaceState (p,σ),w))
      ∂White.noise := hq.stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable fun σ => ∫ z, square μ (input X Y) f (σ,z) ∂Heat.noise K :=
    hsq.stronglyMeasurable.integral_prod_right'.measurable
  have hr := Shell.Fisher.projection μ μ (continuous_input X Y) hf
  simp [Shell.Fisher.gain] at hr
  refine hr.symm.trans ((integral_prod _
    (Shell.Fisher.square_integrable μ μ (continuous_input X Y) hf)).trans ?_)
  rw [Magnetic.integral_state ν X U J D A p hm, Magnetic.integral_state ν X U J D A p hn]
  refine integral_congr_ae (ae_of_all _ fun η => congrArg (Magnetic.posterior ν X U J D A p η * ·) ?_)
  have hz : Measurable (fun z => square μ (input X Y) f (fillRegion (U \ J) p.1.1 η,z)) :=
    hsq.comp measurable_prodMk_left
  rw [← (panel_preserving Y).map_eq, integral_map (panel_preserving Y).measurable.aemeasurable
    hz.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun w => square_update ν X U J D A Y hd hf.measurable p η w)

variable {ν U J D A}

private theorem on_append (hy : Y.support ⊆ U) {g : Magnetic.Sample → ℝ}
    (hg : Magnetic.On U (D ∪ Y.read.toRight) A g) :
    Magnetic.On U D A fun p => ∫ w, g (append X Y.read.toRight (p,w)) ∂White.noise := by
  intro p q h₁ h₂ h₃
  refine integral_congr_ae (ae_of_all _ fun w => hg _ _ h₁ ?_ h₃)
  intro j hj
  by_cases he : j ∈ Y.read.toRight
  · simp only [append, refresh, renew, ite_eq_left he, White.signal, Channel.signal,
      h₁ j.1 (hy (site_mem he))]
  · simp only [append, refresh, renew, ite_eq_right he]
    exact h₂ j ((mem_union.mp hj).resolve_right he)

theorem risk_eq_disjoint (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hy : Y.support ⊆ U)
    (he : Disjoint D Y.read.toRight) (hf : Continuous f) (hl : DependsOn f (U : Set Site)) :
    (∫ p, Precision.risk (Magnetic.state ν X U J D A p) (input X Y) f ∂Magnetic.law ν X A) =
      ∫ p, (f p.1.1 - ∫ σ, f σ ∂(Magnetic.state ν X U J (D ∪ Y.read.toRight) A p).toMeasure) ^ 2
        ∂Magnetic.law ν X A := by
  let g := fun p : Magnetic.Sample => (f p.1.1 -
      ∫ τ, f τ ∂(Magnetic.state ν X U J (D ∪ Y.read.toRight) A p).toMeasure) ^ 2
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

theorem risk_eq (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hy : Y.support ⊆ U)
    (hdis : ∀ j ∈ D, j.1 ∉ Y.support) (hf : Continuous f) (hl : DependsOn f (U : Set Site)) :
    (∫ p, Precision.risk (Magnetic.state ν X U J D A p) (input X Y) f ∂Magnetic.law ν X A) =
      ∫ p, (f p.1.1 - ∫ σ, f σ ∂(Magnetic.state ν X U J (D ∪ Y.read.toRight) A p).toMeasure) ^ 2
        ∂Magnetic.law ν X A :=
  risk_eq_disjoint X Y hν hj hd ha hy
    (disjoint_left.mpr fun j h h' => hdis j h (site_mem h')) hf hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher
end
