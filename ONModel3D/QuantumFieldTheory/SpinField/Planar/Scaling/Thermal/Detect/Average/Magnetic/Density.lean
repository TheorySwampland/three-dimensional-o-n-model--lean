module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Densities and entropy of observed angles and magnetic reports in a window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {ν : Channel.State} {U J : Finset Site} {D : Finset White.Tag} {A : Finset Tag}

theorem full (X : ℝ) (hν : ResamplesWindow β U ν)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    {f : Sample → ℝ≥0∞} (hf : Measurable f) (hu : On U D A f) :
    (∫⁻ p, f p ∂Magnetic.law ν X A) =
      ∫⁻ p, f p * ENNReal.ofReal (weight β ν X U D A p) ∂base := by
  let g := fun p => ENNReal.ofReal (factor A p) * f p
  have hg : Measurable g := (measurable_factor A).ennreal_ofReal.mul hf
  have hh : Measurable (fun p => f p * ENNReal.ofReal (weight β ν X U D A p)) :=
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

theorem observed (X : ℝ) (hν : ResamplesWindow β U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    {f : Sample → ℝ≥0∞} (hf : Measurable f) (hu : On J D A f) :
    (∫⁻ p, f p ∂Magnetic.law ν X A) =
      ∫⁻ p, f p * ENNReal.ofReal (density β ν X U J D A p) ∂base := by
  have h : On U D A f := fun x y he => hu x y fun i hi => he i (hj hi)
  let g := fun p => f p * ENNReal.ofReal (weight β ν X U D A p)
  have hg : Measurable g := hf.mul (measurable_weight ..).ennreal_ofReal
  have hm := refresh_fill (U \ J)
  have hi : Measurable fun p => g (fill (U \ J) p) := hg.comp hm.measurable
  apply (full X hν hd ha hf h).trans
  change (∫⁻ p, g p ∂base) = _
  rw [← hm.lintegral_comp hg,lintegral_prod _ hi.aemeasurable]
  refine lintegral_congr fun p => ?_
  have he (η : Pattern 2 (U \ J)) : f (fill (U \ J) (p,η)) = f p :=
    hu _ _ (fun i hii => by simp [fill,White.fill,fillRegion,hii]) (fun _ _ => rfl) (fun _ _ => rfl)
  have hk : Measurable fun η => ENNReal.ofReal (weight β ν X U D A (fill (U \ J) (p,η))) :=
    ((measurable_weight ..).comp
      ((measurable_fill _).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  simp only [g,he,density]
  rw [lintegral_const_mul _ hk,ofReal_integral_eq_lintegral_ofReal
    (fiber_integrable ν X U _ D A p) (ae_of_all _ fun _ => (weight_pos ..).le)]

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {ν : Channel.State} {U J : Finset Site} {D : Finset White.Tag}
    {A B : Finset Tag}

theorem observed_map (X : ℝ) (hν : ResamplesWindow β U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hab : A ⊆ B)
    {Ω : Type} [MeasurableSpace Ω] {g : Sample → Ω} (hg : Measurable g) (hu : On J D A g) :
    (Magnetic.law ν X B).map g =
      (base.withDensity fun p => ENNReal.ofReal (density β ν X U J D A p)).map g := by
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
  have hl := (measurable_density (β := β) ν X U J D A).ennreal_ofReal
  rw [Measure.map_apply hg hs,Measure.map_apply hg hs,← lintegral_indicator_one (hg hs),
    ← lintegral_indicator_one (hg hs),observed X hν hj hd ha hq hd',
    lintegral_withDensity_eq_lintegral_mul _ hl hq]
  exact lintegral_congr fun _ => mul_comm _ _

theorem law_density (X : ℝ) (hν : ResamplesWindow β U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hab : A ⊆ B) :
    Dual.Density same base (Magnetic.law ν X B) (labels (White.labels J D) A)
      (fun p => Real.log (density β ν X U J D A p)) where
  meas := (measurable_density ..).log
  use := on_iff.mp fun p q h₁ h₂ h₃ => congrArg Real.log (density_on ν X J hd ha p q h₁ h₂ h₃)
  finite := log_integrable ..
  formula g hg hu := by
    have hl := (measurable_density (β := β) ν X U J D A).ennreal_ofReal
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

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {ν : Channel.State} {U : Finset Site} {A : Finset Tag} {F G : Finset Entry}

variable (β) in
def likelihood (ν : Channel.State) (X : ℝ) (U : Finset Site) (F : Finset Entry) :=
  density β ν X U F.toLeft.toLeft F.toLeft.toRight F.toRight

variable (β) in
def score (ν : Channel.State) (X : ℝ) (U : Finset Site) (F : Finset Entry) (p : Sample) :=
  Real.log (likelihood β ν X U F p)

theorem score_integrable (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (F : Finset Entry) (A : Finset Tag) :
    Integrable (score β ν X U F) (Magnetic.law ν X A) :=
  log_integrable ..

theorem score_density (X : ℝ) (hν : ResamplesWindow β U ν)
    (hf : Inside U F) (ha : F.toRight ⊆ A) :
    Dual.Density same base (Magnetic.law ν X A) F (score β ν X U F) := by
  have h := law_density X hν hf.truth hf.white hf.magnetic ha
  rw [decompose] at h
  exact h

theorem H_eq (X : ℝ) (hν : ResamplesWindow β U ν)
    (hf : Inside U F) (ha : F.toRight ⊆ A) :
    H ν X F = (∑ i ∈ F, charge ν X i) - ∫ p, score β ν X U F p ∂Magnetic.law ν X A := by
  rw [H,← cost_eq ν X ha,(score_density X hν hf ha).compute]

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) (Q : Finset Site)

theorem nextDensity_measurable :
    Measurable (Function.uncurry fun p => nextDensity β ν X U J D A p Q) :=
  ((measurable_density ..).comp (measurable_fill Q)).div
    ((measurable_density ..).comp measurable_fst)

variable {U J Q}

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end
