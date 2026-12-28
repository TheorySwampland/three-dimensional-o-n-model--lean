module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Weight

/-! # The density of the observed mixed record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {ν : Channel.State} {U J : Finset Site} {D : Finset White.Tag} {A : Finset Tag}

theorem full (X : ℝ) (hν : ResamplesWindow betaChi U ν)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    {f : Sample → ℝ≥0∞} (hf : Measurable f) (hu : On U D A f) :
    (∫⁻ p, f p ∂law ν X A) =
      ∫⁻ p, f p * ENNReal.ofReal (weight ν X U D A p) ∂base := by
  let g := fun p => ENNReal.ofReal (factor A p) * f p
  have hg : Measurable g := (measurable_factor A).ennreal_ofReal.mul hf
  have hh : Measurable (fun p => f p * ENNReal.ofReal (weight ν X U D A p)) :=
    hf.mul (measurable_weight ν X U D A).ennreal_ofReal
  rw [lintegral_law ν X _ hf, lintegral_prod_symm _ hg.aemeasurable,
    lintegral_prod_symm _ hh.aemeasurable]
  refine lintegral_congr fun y => ?_
  have ht : White.On U D (fun p => g (p,y)) := by
    intro p q h₁ h₂
    have he : ∀ j ∈ A, (p,y).2 j = (q,y).2 j := fun _ _ => rfl
    exact congrArg₂ (· * ·) (congrArg ENNReal.ofReal (factor_on (p := (p,y)) (q := (q,y)) ha h₁ he))
      (hu (p,y) (q,y) h₁ h₂ he)
  refine (White.full X hν hd (hg.comp measurable_prodMk_right) ht).trans ?_
  refine lintegral_congr fun p => ?_
  simp only [Function.comp_apply,g,weight,ENNReal.ofReal_mul (White.weight_pos ..).le]
  ac_rfl

theorem refresh_fill (V : Finset Site) :
    MeasurePreserving (fill V) (base.prod (reference 2 V)) base :=
  ((White.refresh_fill V).prod (MeasurePreserving.id bits)).comp
    (((measurePreserving_prodAssoc White.base (reference 2 V) bits).symm _).comp
      (((MeasurePreserving.id White.base).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc White.base bits (reference 2 V))))

theorem observed (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    {f : Sample → ℝ≥0∞} (hf : Measurable f) (hu : On J D A f) :
    (∫⁻ p, f p ∂law ν X A) =
      ∫⁻ p, f p * ENNReal.ofReal (density ν X U J D A p) ∂base := by
  have h : On U D A f := fun x y he => hu x y fun i hi => he i (hj hi)
  let g := fun p => f p * ENNReal.ofReal (weight ν X U D A p)
  have hg : Measurable g := hf.mul (measurable_weight ..).ennreal_ofReal
  have hm := refresh_fill (U \ J)
  have hi : Measurable fun p => g (fill (U \ J) p) := hg.comp hm.measurable
  apply (full X hν hd ha hf h).trans
  change (∫⁻ p, g p ∂base) = _
  rw [← hm.lintegral_comp hg,lintegral_prod _ hi.aemeasurable]
  refine lintegral_congr fun p => ?_
  have he (η : Pattern 2 (U \ J)) : f (fill (U \ J) (p,η)) = f p :=
    hu _ _ (fun i hii => by simp [fill,White.fill,fillRegion,hii]) (fun _ _ => rfl) (fun _ _ => rfl)
  have hk : Measurable fun η => ENNReal.ofReal (weight ν X U D A (fill (U \ J) (p,η))) :=
    ((measurable_weight ..).comp
      ((measurable_fill _).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  simp only [g,he,density]
  rw [lintegral_const_mul _ hk,ofReal_integral_eq_lintegral_ofReal
    (fiber_integrable ν X U _ D A p) (ae_of_all _ fun _ => (weight_pos ..).le)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
