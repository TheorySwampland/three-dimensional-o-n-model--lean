module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Signal

/-! # Law of the record relative to independent fair pairs

The true angles and the Gaussian reports keep their original law.
The sign likelihood depends on this history and on the active pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {ν : Channel.State} {U J : Finset Site} {D : Finset White.Tag} {A : Finset Tag}

theorem density_empty (ν : Channel.State) (X : ℝ) (U J : Finset Site)
    (D : Finset White.Tag) (p : Sample) :
    density ν X U J D ∅ p = White.density ν X U J D p.1 := by
  simp only [density,weight,fill,factor,prod_empty,mul_one,White.density]

theorem evidence_on (ν : Channel.State) (X : ℝ) (J : Finset Site)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    On J D A (evidence ν X U J D A) := by
  intro p q h₁ h₂ h₃
  exact congrArg₂ (· / ·) (density_on ν X J hd ha _ _ h₁ h₂ h₃)
    (density_on ν X J hd (A := ∅) (by simp) _ _ h₁ h₂ (by simp))

theorem lintegral_evidence (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    {f : Sample → ℝ≥0∞} (hf : Measurable f) (hu : On J D A f) :
    (∫⁻ p, f p ∂law ν X A) =
      ∫⁻ p, f p * ENNReal.ofReal (evidence ν X U J D A p) ∂(White.law ν X).prod bits := by
  have h₁ : Measurable fun p => f p * ENNReal.ofReal (density ν X U J D A p) :=
    hf.mul (measurable_density ν X U J D A).ennreal_ofReal
  have h₂ : Measurable fun p => f p * ENNReal.ofReal (evidence ν X U J D A p) :=
    hf.mul (measurable_evidence ν X U J D A).ennreal_ofReal
  rw [observed X hν hj hd ha hf hu,lintegral_prod_symm _ h₁.aemeasurable,
    lintegral_prod_symm _ h₂.aemeasurable]
  refine lintegral_congr fun y => ?_
  have ht : White.On J D (fun p => f (p,y) * ENNReal.ofReal (evidence ν X U J D A (p,y))) :=
    fun p q he hw => congrArg₂ (· * ·) (hu _ _ he hw (fun _ _ => rfl))
      (congrArg ENNReal.ofReal (evidence_on ν X J hd ha _ _ he hw (fun _ _ => rfl)))
  refine Eq.trans ?_ (White.observed X hν hj hd (h₂.comp measurable_prodMk_right) ht).symm
  refine lintegral_congr fun p => ?_
  have hm : density ν X U J D ∅ (p,y) = White.density ν X U J D p := density_empty ..
  simp only [Function.comp_apply]
  rw [mul_assoc,← ENNReal.ofReal_mul (evidence_pos ..).le,
    ← hm,evidence,div_mul_cancel₀ _ (density_pos ..).ne']

theorem map_evidence (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    {E : Type} [MeasurableSpace E] {f : Sample → E} (hf : Measurable f) (hu : On J D A f) :
    (law ν X A).map f = (((White.law ν X).prod bits).withDensity
      fun p => ENNReal.ofReal (evidence ν X U J D A p)).map f := by
  ext s hs
  have hm : Measurable (s.indicator (1 : E → ℝ≥0∞)) := measurable_const.indicator hs
  have h : Measurable fun p => s.indicator (1 : E → ℝ≥0∞) (f p) :=
    (measurable_const.indicator hs).comp hf
  have he := lintegral_evidence X hν hj hd ha h
    (fun p q h₁ h₂ h₃ => congrArg _ (hu _ _ h₁ h₂ h₃))
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs,lintegral_map
    hm hf,lintegral_map hm hf,
    he,lintegral_withDensity_eq_lintegral_mul _ (measurable_evidence ..).ennreal_ofReal h]
  exact lintegral_congr fun _ => mul_comm _ _

theorem integral_evidence (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    {f : Sample → ℝ} (hf : Measurable f) (hu : On J D A f) :
    (∫ p, f p ∂law ν X A) =
      ∫ p, f p * evidence ν X U J D A p ∂(White.law ν X).prod bits := by
  have hi (μ : Measure Sample) : (∫ p, f p ∂μ) = ∫ x, x ∂μ.map f :=
    (integral_map (μ := μ) (f := fun x : ℝ => x) hf.aemeasurable
      measurable_id.aestronglyMeasurable).symm
  rw [hi,map_evidence X hν hj hd ha hf hu,← hi,
    integral_withDensity_eq_integral_toReal_smul (measurable_evidence ..).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (evidence_pos ..).le,smul_eq_mul,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
