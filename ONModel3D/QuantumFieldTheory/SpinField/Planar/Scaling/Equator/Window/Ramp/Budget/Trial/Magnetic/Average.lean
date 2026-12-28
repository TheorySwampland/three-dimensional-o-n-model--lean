module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Comparison

/-! # Integrating a test over one new coordinate

Refresh the added coordinates under the product reference first.
Dividing their joint density by the old density then gives the
conditional integral under the original mixed experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {ν : Channel.State} {X : ℝ} {U : Finset Site} {F G : Finset Entry}
    {f : Sample → ℝ}

theorem measurable_likelihood (ν : Channel.State) (X : ℝ) (U : Finset Site) (F : Finset Entry) :
    Measurable (likelihood ν X U F) := measurable_density ..

theorem uses_likelihood (ν : Channel.State) (X : ℝ) (hf : Inside U F) :
    Uses same F (likelihood ν X U F) := by
  have h := on_iff.mp (density_on ν X F.toLeft.toLeft hf.white hf.magnetic)
  rw [decompose] at h
  exact h

theorem integrable_iff (hν : ResamplesWindow betaChi U ν) (hF : Inside U F)
    (hf : Measurable f) (hu : Uses same F f) :
    Integrable f (law ν X F.toRight) ↔
      Integrable (fun p => f p * likelihood ν X U F p) base := by
  have ht : On F.toLeft.toLeft F.toLeft.toRight F.toRight f := by
    rw [on_iff,decompose]
    exact hu
  have he := observed_map X hν hF.truth hF.white hF.magnetic (Subset.refl _) hf ht
  have hi (μ : Measure Sample) : Integrable f μ ↔ Integrable id (μ.map f) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hf.aemeasurable).symm
  rw [hi,he,← hi,integrable_withDensity_iff_integrable_smul'
    (measurable_density ..).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [likelihood,ENNReal.toReal_ofReal (density_pos ..).le,smul_eq_mul,mul_comm]

theorem integral_weight (hν : ResamplesWindow betaChi U ν) (hF : Inside U F)
    (hf : Measurable f) (hu : Uses same F f) :
    (∫ p, f p ∂law ν X F.toRight) = ∫ p, f p * likelihood ν X U F p ∂base := by
  rw [(score_density X hν hF (Subset.refl _)).formula _ hf hu]
  simp only [score,Real.exp_log (likelihood_pos ..)]

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {r : Sample × Ω → Sample}

/-- Agreement on F, together with equality of the new coordinates,
determines the whole record G. -/
def Refines (F G : Finset Entry) (r : Sample × Ω → Sample) : Prop :=
  ∀ p q : Sample, (∀ i ∈ F, same i p q) → ∀ y, ∀ i ∈ G, same i (r (p,y)) (r (q,y))

theorem average (hν : ResamplesWindow betaChi U ν) (hF : Inside U F) (hG : Inside U G)
    (hr : MeasurePreserving r (base.prod ρ) base) (he : Refines F G r)
    (hf : Measurable f) (hu : Uses same G f) (hi : Integrable f (law ν X G.toRight)) :
    let g := fun p => ∫ y, f (r (p,y)) *
      (likelihood ν X U G (r (p,y)) / likelihood ν X U F p) ∂ρ
    Integrable g (law ν X F.toRight) ∧
      (∫ p, g p ∂law ν X F.toRight) = ∫ p, f p ∂law ν X G.toRight := by
  intro g
  let k := fun p => f p * likelihood ν X U G p
  let t := fun p => ∫ y, k (r (p,y)) ∂ρ
  have hk : Measurable k := hf.mul (measurable_likelihood ..)
  have ht : Measurable t :=
    (hk.comp hr.measurable).stronglyMeasurable.integral_prod_right'.measurable
  have hu' : Uses same F t := by
    intro p q h
    exact integral_congr_ae (ae_of_all _ fun y => congrArg₂ (· * ·)
      (hu _ _ (he p q h y)) (uses_likelihood ν X hG _ _ (he p q h y)))
  have hi' : Integrable (fun z => k (r z)) (base.prod ρ) :=
    hr.integrable_comp_of_integrable ((integrable_iff hν hG hf hu).mp hi)
  have eq (p : Sample) : g p = t p / likelihood ν X U F p := by
    simp only [g,t,k,← mul_div_assoc,integral_div]
  have hm : Measurable g := (funext eq).symm ▸ ht.div (measurable_likelihood ..)
  have hd : Uses same F g := fun p q hh => by
    rw [eq,eq,hu' p q hh,uses_likelihood ν X hF p q hh]
  have hmul (p) : g p * likelihood ν X U F p = t p := by
    rw [eq,div_mul_cancel₀ _ (likelihood_pos ..).ne']
  rw [integrable_iff hν hF hm hd,integral_weight hν hF hm hd,integral_weight hν hG hf hu]
  simp only [hmul]
  refine ⟨hi'.integral_prod_left,?_⟩
  have hchange : (∫ p, k p ∂base) = ∫ z, k (r z) ∂base.prod ρ := by
    conv_lhs => rw [← hr.map_eq]
    exact integral_map hr.measurable.aemeasurable hk.aestronglyMeasurable
  exact (integral_prod _ hi').symm.trans hchange.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
