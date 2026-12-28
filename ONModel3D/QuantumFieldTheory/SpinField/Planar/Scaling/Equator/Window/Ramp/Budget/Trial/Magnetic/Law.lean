module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Factor

/-! # Compatibility of the finite magnetic experiments

Integrating out any inactive pair of signs cancels its conditional
likelihood even for tests that use all spins and all Gaussian reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) {A B : Finset Tag} {j : Tag}

@[simp] theorem law_empty : law ν X ∅ = (White.law ν X).prod bits := by
  simp [law,factor]

theorem lintegral_law (A : Finset Tag) {f : Sample → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂law ν X A) =
      ∫⁻ p, ENNReal.ofReal (factor A p) * f p ∂(White.law ν X).prod bits :=
  lintegral_withDensity_eq_lintegral_mul _ (measurable_factor A).ennreal_ofReal hf

theorem erase_one (hj : j ∉ B) {f : Sample → ℝ≥0∞} (hf : Measurable f)
    (he : ∀ p y, f (replace j (p,y)) = f p) :
    (∫⁻ p, f p ∂law ν X (insert j B)) = ∫⁻ p, f p ∂law ν X B := by
  let g := fun p => ENNReal.ofReal (factor (insert j B) p) * f p
  have hg : Measurable g := (measurable_factor _).ennreal_ofReal.mul hf
  have hr := bits_fresh (White.law ν X) j
  have hk : Measurable fun p => g (replace j p) := hg.comp hr.measurable
  rw [lintegral_law ν X _ hf, lintegral_law ν X _ hf, ← hr.lintegral_comp hg,
    lintegral_prod _ hk.aemeasurable]
  refine lintegral_congr fun p => ?_
  have hm : Measurable fun y => ENNReal.ofReal (channel j (replace j (p,y))) :=
    ((measurable_channel j).comp (hr.measurable.comp measurable_prodMk_left)).ennreal_ofReal
  simp only [g,he,factor_insert hj,ENNReal.ofReal_mul (channel_pos _ _).le,mul_assoc]
  rw [lintegral_mul_const _ hm,channel_mass,one_mul]

/-- A test that only uses magnetic letters in A has the same integral
under any larger experiment B. -/
theorem forget (hab : A ⊆ B) {f : Sample → ℝ≥0∞} (hf : Measurable f)
    (he : ∀ p q, p.1 = q.1 → (∀ i ∈ A, p.2 i = q.2 i) → f p = f q) :
    (∫⁻ p, f p ∂law ν X B) = ∫⁻ p, f p ∂law ν X A := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : B ⊆ A
    · rw [Subset.antisymm h hab]
    obtain ⟨j,hj,ha⟩ := not_subset.mp h
    have hs : A ⊆ B.erase j := fun i hi =>
      mem_erase.mpr ⟨fun hij => ha (hij ▸ hi), hab hi⟩
    refine Eq.trans ?_ (ih _ (erase_ssubset hj) hs)
    conv_lhs => rw [← insert_erase hj]
    apply erase_one ν X (notMem_erase _ _) hf
    intro p y
    exact he _ _ rfl (fun i hi => Function.update_of_ne (show i ≠ j from fun h => ha (h ▸ hi)) _ _)

instance (A : Finset Tag) : IsProbabilityMeasure (law ν X A) where
  measure_univ := by
    have h := forget ν X (empty_subset A) (f := fun _ => 1) measurable_const
      (fun _ _ _ _ => rfl)
    simpa using h

theorem map_forget {Ω : Type} [MeasurableSpace Ω] (hab : A ⊆ B)
    {f : Sample → Ω} (hf : Measurable f)
    (he : ∀ p q, p.1 = q.1 → (∀ i ∈ A, p.2 i = q.2 i) → f p = f q) :
    (law ν X B).map f = (law ν X A).map f := by
  ext s hs
  rw [Measure.map_apply hf hs,Measure.map_apply hf hs,← lintegral_indicator_one (hf hs),
    ← lintegral_indicator_one (hf hs)]
  refine forget ν X hab (measurable_const.indicator (hf hs)) ?_
  intro p q h₁ h₂
  by_cases hp : f p ∈ s
  · have hq : f q ∈ s := by rw [← he p q h₁ h₂]; exact hp
    rw [Set.indicator_of_mem (show p ∈ f ⁻¹' s from hp),
      Set.indicator_of_mem (show q ∈ f ⁻¹' s from hq)]
    rfl
  have hq : f q ∉ s := by rw [← he p q h₁ h₂]; exact hp
  rw [Set.indicator_of_notMem (show p ∉ f ⁻¹' s from hp),
    Set.indicator_of_notMem (show q ∉ f ⁻¹' s from hq)]

theorem marginal (A : Finset Tag) :
    MeasurePreserving Prod.fst (law ν X A) (White.law ν X) := by
  refine ⟨measurable_fst,?_⟩
  rw [map_forget ν X (empty_subset A) measurable_fst (fun _ _ h _ => h),law_empty]
  exact measurePreserving_fst.map_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
