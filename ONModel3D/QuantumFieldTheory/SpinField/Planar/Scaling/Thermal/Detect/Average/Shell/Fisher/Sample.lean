module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Ratio

/-! Given the recorded spins, old Gaussian reports and magnetic prefix,
resampling the spin field preserves every test of this same history
and all the spins of the window, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Fisher

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics ProbabilityTheory

open Budget.Trial Budget.Trial.Magnetic
open scoped ENNReal

variable {ν : Channel.State} {U J : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag}

private theorem replace_on {Y : Type*} {f : Sample → Y} (h : On U D A f)
    {p q : Sample} (h₁ : ∀ j ∈ J, p.1.1 j = q.1.1 j)
    (h₂ : ∀ j ∈ D, p.1.2 j = q.1.2 j) (h₃ : ∀ j ∈ A, p.2 j = q.2 j)
    (η : Pattern 2 (U \ J)) : f (fill (U \ J) (p,η)) = f (fill (U \ J) (q,η)) := by
  refine h _ _ ?_ h₂ h₃
  intro i hi
  by_cases hj : i ∈ J
  · simp [fill,White.fill,fillRegion,hj,h₁ i hj]
  simp [fill,White.fill,fillRegion,hj,hi]

variable (X : ℝ) (hν : ResamplesWindow β U ν) (hj : J ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)

include hν hj hd ha in
theorem lintegral_resample {f : Sample → ℝ≥0∞} (hf : Measurable f) (hu : On U D A f) :
    (∫⁻ u, f (replaceState u) ∂Magnetic.law ν X A ⊗ₘ Budget.Trial.Magnetic.stateKernel β ν X U J D A) =
      ∫⁻ p, f p ∂Magnetic.law ν X A := by
  let R := U \ J
  let H := fun p : Sample × Pattern 2 R =>
    ENNReal.ofReal (Budget.Trial.Magnetic.posterior β ν X U J D A p.1 p.2) * f (fill R p)
  let F := fun p => ∫⁻ η, H (p,η) ∂reference 2 R
  have hm : Measurable H := (Budget.Trial.Magnetic.measurable_posterior ..).ennreal_ofReal.mul
    (hf.comp (measurable_fill _))
  have hv : Measurable F := hm.lintegral_prod_right'
  have hs : On J D A F := by
    intro p q h₁ h₂ h₃
    apply lintegral_congr
    intro η
    have h₄ := replace_on hu h₁ h₂ h₃ η
    have h₅ := replace_on (Budget.Trial.Magnetic.weight_on (β := β) ν X hd ha) h₁ h₂ h₃ η
    simp only [H,R,Budget.Trial.Magnetic.posterior,h₄,h₅,Budget.Trial.Magnetic.density_on ν X J hd ha p q h₁ h₂ h₃]
  have ht : Measurable (fun u : Sample × Channel.Field => f (replaceState u)) :=
    hf.comp measurable_replaceState
  have he : (∫⁻ u, f (replaceState u) ∂Magnetic.law ν X A ⊗ₘ Budget.Trial.Magnetic.stateKernel β ν X U J D A) =
      ∫⁻ p, F p ∂Magnetic.law ν X A := by
    rw [Measure.lintegral_compProd ht]
    refine lintegral_congr fun p => ?_
    have hh : Measurable (fun σ => f (replaceState (p,σ))) :=
      ht.comp measurable_prodMk_left
    exact Budget.Trial.Magnetic.lintegral_state ν X U J D A p hh
  let k := fun p => f p * ENNReal.ofReal (Budget.Trial.Magnetic.weight β ν X U D A p)
  have hk : Measurable k := hf.mul (Budget.Trial.Magnetic.measurable_weight ..).ennreal_ofReal
  have hw := refresh_fill R
  rw [he,Budget.Trial.Magnetic.observed X hν hj hd ha hv hs, Budget.Trial.Magnetic.full X hν hd ha hf hu]
  change _ = ∫⁻ p, k p ∂base
  have hk' : Measurable (fun p => k (fill R p)) := hk.comp hw.measurable
  rw [← hw.lintegral_comp hk, lintegral_prod _ hk'.aemeasurable]
  apply lintegral_congr
  intro p
  unfold F
  have hm' : Measurable (fun η => H (p,η)) := hm.comp measurable_prodMk_left
  rw [← lintegral_mul_const _ hm']
  refine lintegral_congr fun η => ?_
  have hd₀ := Budget.Trial.Magnetic.density_pos (β := β) ν X U J D A p
  dsimp only [k,H,R]
  rw [mul_comm _ (f _), mul_assoc, ← ENNReal.ofReal_mul (Budget.Trial.Magnetic.posterior_pos ..).le,
    Budget.Trial.Magnetic.posterior,div_mul_cancel₀ _ hd₀.ne']

include hν hj hd ha in
theorem sample_map {Y : Type*} [MeasurableSpace Y] {f : Sample → Y}
    (hf : Measurable f) (hu : On U D A f) :
    (Magnetic.law ν X A ⊗ₘ Budget.Trial.Magnetic.stateKernel β ν X U J D A).map (f ∘ replaceState) =
      (Magnetic.law ν X A).map f := by
  ext s hs
  have hm := hf.comp measurable_replaceState
  rw [Measure.map_apply hm hs,Measure.map_apply hf hs,← lintegral_indicator_one (hm hs),
    ← lintegral_indicator_one (hf hs)]
  let k := (f ⁻¹' s).indicator (1 : Sample → ℝ≥0∞)
  have hk : Measurable k := measurable_const.indicator (hf hs)
  have ho : On U D A k := by
    intro p q h₁ h₂ h₃
    by_cases hp : p ∈ f ⁻¹' s
    · have hq : q ∈ f ⁻¹' s := show f q ∈ s by rw [← hu p q h₁ h₂ h₃]; exact hp
      unfold k
      rw [Set.indicator_of_mem hp,Set.indicator_of_mem hq]
      rfl
    have hq : q ∉ f ⁻¹' s := fun h => hp (show f p ∈ s by rw [hu p q h₁ h₂ h₃]; exact h)
    unfold k
    rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem hq]
  refine Eq.trans ?_ (lintegral_resample X hν hj hd ha hk ho)
  apply lintegral_congr
  intro q
  by_cases hp : replaceState q ∈ f ⁻¹' s
  · rw [Set.indicator_of_mem (show q ∈ (f ∘ replaceState) ⁻¹' s from hp), Set.indicator_of_mem hp]
    rfl
  rw [Set.indicator_of_notMem (show q ∉ (f ∘ replaceState) ⁻¹' s from hp), Set.indicator_of_notMem hp]

include hν hj hd ha in
theorem sample_integral {f : Sample → ℝ} (hf : Measurable f) (hu : On U D A f)
    (hi : Integrable f (Magnetic.law ν X A)) :
    Integrable (fun p => ∫ σ, f (replaceState (p,σ)) ∂(Budget.Trial.Magnetic.state β ν X U J D A p).toMeasure)
      (Magnetic.law ν X A) ∧
      (∫ p, ∫ σ, f (replaceState (p,σ)) ∂(Budget.Trial.Magnetic.state β ν X U J D A p).toMeasure ∂Magnetic.law ν X A) =
        ∫ p, f p ∂Magnetic.law ν X A := by
  have hm := hf.comp measurable_replaceState
  have he := sample_map X hν hj hd ha hf hu
  have hv : Integrable id ((Magnetic.law ν X A).map f) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hf.aemeasurable).mpr hi
  rw [← he] at hv
  have hw : Integrable (fun u => f (replaceState u)) (Magnetic.law ν X A ⊗ₘ Budget.Trial.Magnetic.stateKernel β ν X U J D A) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mp hv
  refine ⟨hw.integral_compProd, (Measure.integral_compProd hw).symm.trans ?_⟩
  have h := congrArg (fun μ => ∫ x, id x ∂μ) he
  rw [integral_map hm.aemeasurable measurable_id.aestronglyMeasurable,
    integral_map hf.aemeasurable measurable_id.aestronglyMeasurable] at h
  exact h

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics ProbabilityTheory
open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Construction.Posterior.Precision (risk)

variable {U J : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    (ν : Channel.State) (X : ℝ) {K : Type} [Fintype K]
    {f : Channel.Field → ℝ} {S : K → Channel.Field → ℝ}

theorem hidden_on (J : Finset Site) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    On J D A (Budget.Trial.Magnetic.hidden β ν X U J D A) := by
  intro p q h₁ h₂ h₃
  have h : Budget.Trial.Magnetic.posterior β ν X U J D A p = Budget.Trial.Magnetic.posterior β ν X U J D A q := by
    funext η
    rw [Budget.Trial.Magnetic.posterior,Budget.Trial.Magnetic.posterior,
      Budget.Trial.Magnetic.density_on ν X J hd ha p q h₁ h₂ h₃]
    exact congrArg (· / _) (Budget.Trial.Magnetic.weight_on ν X hd ha _ _ (filled_eq h₁ η) h₂ h₃)
  exact Subtype.ext (congrArg (fun g : Pattern 2 (U \ J) → ℝ => (reference 2 (U \ J)).withDensity
    (fun η => ENNReal.ofReal (g η))) h)

theorem risk_on (J : Finset Site) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hs : ∀ j, Measurable (S j)) (hu : ∀ j, DependsOn (S j) (U : Set Site))
    (hf : Measurable f) (hl : DependsOn f (U : Set Site)) :
    On J D A (fun p => Stress.Fixed.Construction.Posterior.Precision.risk (Budget.Trial.Magnetic.state β ν X U J D A p) S f) := by
  intro p q h₁ h₂ h₃
  have he : f ∘ fillRegion (U \ J) p.1.1 = f ∘ fillRegion (U \ J) q.1.1 :=
    funext fun η => hl (filled_eq h₁ η)
  have hw : (fun j => S j ∘ fillRegion (U \ J) p.1.1) =
      fun j => S j ∘ fillRegion (U \ J) q.1.1 :=
    funext fun j => funext fun η => hu j (filled_eq h₁ η)
  simp only [Budget.Trial.Magnetic.state]
  rw [risk_image _ (continuous_fill _ _).measurable hs hf,
    risk_image _ (continuous_fill _ _).measurable hs hf,
    hidden_on ν X J hd ha p q h₁ h₂ h₃,he,hw]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher
end
