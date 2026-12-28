module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Log

/-! # Variational entropy of a mixed observation

The sampling experiment can contain additional magnetic entries.
Only those in the observed subcollection enter its likelihood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {ν : Channel.State} {U J : Finset Site} {D : Finset White.Tag}
    {A B : Finset Tag}

theorem observed_map (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hab : A ⊆ B)
    {Ω : Type} [MeasurableSpace Ω] {g : Sample → Ω} (hg : Measurable g) (hu : On J D A g) :
    (law ν X B).map g =
      (base.withDensity fun p => ENNReal.ofReal (density ν X U J D A p)).map g := by
  rw [map_forget ν X hab hg (fun p q he hb => hu p q
    (fun i _ => by rw [he]) (fun j _ => by rw [he]) hb)]
  ext s hs
  let q := (g ⁻¹' s).indicator (1 : Sample → ℝ≥0∞)
  have hq : Measurable q := measurable_const.indicator (hg hs)
  have hd' : On J D A q := by
    intro p r h₁ h₂ h₃
    have he := hu p r h₁ h₂ h₃
    have hq (x : Sample) : q x = s.indicator (fun _ => 1) (g x) := by
      unfold q
      by_cases hx : g x ∈ s
      · rw [Set.indicator_of_mem (show x ∈ g ⁻¹' s from hx),Set.indicator_of_mem hx]; rfl
      rw [Set.indicator_of_notMem (show x ∉ g ⁻¹' s from hx),Set.indicator_of_notMem hx]
    rw [hq,hq,he]
  have hl := (measurable_density ν X U J D A).ennreal_ofReal
  rw [Measure.map_apply hg hs,Measure.map_apply hg hs,← lintegral_indicator_one (hg hs),
    ← lintegral_indicator_one (hg hs),observed X hν hj hd ha hq hd',
    lintegral_withDensity_eq_lintegral_mul _ hl hq]
  exact lintegral_congr fun _ => mul_comm _ _

theorem law_density (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hab : A ⊆ B) :
    Dual.Density same base (law ν X B) (labels (White.labels J D) A)
      (fun p => Real.log (density ν X U J D A p)) where
  meas := (measurable_density ..).log
  use := on_iff.mp fun p q h₁ h₂ h₃ => congrArg Real.log (density_on ν X J hd ha p q h₁ h₂ h₃)
  finite := log_integrable ..
  formula g hg hu := by
    have hl := (measurable_density ν X U J D A).ennreal_ofReal
    have he := observed_map X hν hj hd ha hab hg (on_iff.mpr hu)
    have hi (μ : Measure Sample) : (∫ p, g p ∂μ) = ∫ x, x ∂μ.map g :=
      (integral_map (μ := μ) (f := fun x : ℝ => x) hg.aemeasurable
        measurable_id.aestronglyMeasurable).symm
    rw [hi,he,← hi,integral_withDensity_eq_integral_toReal_smul hl
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (density_pos ..).le,smul_eq_mul,
      Real.exp_log (density_pos ..),mul_comm]

theorem cost_density (X : ℝ) (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hab : A ⊆ B) :
    cost same base (law ν X B) (labels (White.labels J D) A) =
      ∫ p, Real.log (density ν X U J D A p) ∂law ν X B :=
  (law_density X hν hj hd ha hab).compute

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
