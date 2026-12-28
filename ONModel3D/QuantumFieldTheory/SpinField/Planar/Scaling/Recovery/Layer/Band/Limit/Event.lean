module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band
import Mathlib.Tactic.Linarith

/-! The reported variation is the largest probability difference
between the true experiment and the experiment with conditionally
independent endpoints. The maximizing event can depend on the report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band

open MeasureTheory ProbabilityTheory Filter
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Gap.Report (Test error)
open scoped ProbabilityTheory

variable {Ω U V Y E : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSpace Y] [MeasurableSpace E]

private theorem indicator_test {s : Set E} (hs : MeasurableSet s) :
    Test (s.indicator (fun _ => (1:ℝ))) 1 := by
  refine ⟨measurable_const.indicator hs,fun x => ?_⟩
  by_cases h : x ∈ s <;> simp [h]

private theorem event_le (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set E} (hs : MeasurableSet s) : P.real s - Q.real s ≤ tvDist P Q / 2 := by
  let f := s.indicator (fun _ => (1:ℝ))
  have hf : Test (fun x => 2*f x - 1) 1 := by
    refine ⟨((indicator_test hs).1.const_mul _).sub measurable_const,fun x => ?_⟩
    by_cases h : x ∈ s <;> norm_num [f,h]
  have he (μ : Measure E) [IsProbabilityMeasure μ] :
      (∫ x, 2*f x - 1 ∂μ) = 2*μ.real s - 1 := by
    rw [integral_sub (((indicator_test hs).integrable μ).const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    exact congrArg (fun z : ℝ => 2*z-1) (integral_indicator_one hs)
  have h := (le_abs_self _).trans (hf.variation (μ := P) (ν := Q))
  rw [he,he] at h
  linarith only [h]

private theorem section_mass (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (K : Kernel Y E) [IsMarkovKernel K] {s : Set (Y × E)} (hs : MeasurableSet s) :
    Integrable (fun y => (K y).real (Prod.mk y ⁻¹' s)) ρ ∧
      (ρ ⊗ₘ K).real s = ∫ y, (K y).real (Prod.mk y ⁻¹' s) ∂ρ := by
  have ht := indicator_test hs
  have he (y : Y) : (K y).real (Prod.mk y ⁻¹' s) =
      ∫ p, s.indicator (fun _ => (1:ℝ)) (y,p) ∂K y := by
    rw [← integral_indicator_one (measurable_prodMk_left hs)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    change (Prod.mk y ⁻¹' s).indicator (fun _ => (1:ℝ)) p = s.indicator (fun _ => (1:ℝ)) (y,p)
    by_cases hp : (y,p) ∈ s
    · have hp' : p ∈ Prod.mk y ⁻¹' s := hp
      rw [Set.indicator_of_mem hp',Set.indicator_of_mem hp]
    · have hp' : p ∉ Prod.mk y ⁻¹' s := hp
      rw [Set.indicator_of_notMem hp',Set.indicator_of_notMem hp]
  simp_rw [he]
  constructor
  · exact (show Test (fun y => ∫ p, s.indicator (fun _ => (1:ℝ)) (y,p) ∂K y) 1 from
      ⟨(ht.1.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable,
        fun y => (ht.comp measurable_prodMk_left).mean _⟩).integrable ρ
  · exact (integral_indicator_one hs).symm.trans (Measure.integral_compProd (ht.integrable _))

def observed (μ : Measure Ω) (x : Ω → U) (z : Ω → V) (R : Ω → Y) :=
  μ.map fun a => (R a,x a,z a)

variable [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]

def separate (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → U) (z : Ω → V) (R : Ω → Y) :=
  μ.map R ⊗ₘ (condDistrib x R μ ×ₖ condDistrib z R μ)

variable {x : Ω → U} {z : Ω → V} {R : Ω → Y}

private theorem difference (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hx : Measurable x) (hz : Measurable z) (hR : Measurable R)
    {s : Set (Y × U × V)} (hs : MeasurableSet s) :
    let P := condDistrib (fun a => (x a,z a)) R μ
    let Q := condDistrib x R μ ×ₖ condDistrib z R μ
    let f := fun y => (P y).real (Prod.mk y ⁻¹' s) - (Q y).real (Prod.mk y ⁻¹' s)
    Integrable f (μ.map R) ∧
      (observed μ x z R).real s - (separate μ x z R).real s = ∫ y, f y ∂μ.map R := by
  intro P Q f
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  obtain ⟨h₁,hp⟩ := section_mass (μ.map R) P hs
  obtain ⟨h₂,hq⟩ := section_mass (μ.map R) Q hs
  have he : μ.map R ⊗ₘ P = observed μ x z R :=
    compProd_map_condDistrib hR.aemeasurable (hx.prodMk hz).aemeasurable
  refine ⟨h₁.sub h₂,?_⟩
  rw [← he, hp, separate, hq, ← integral_sub h₁ h₂]

theorem difference_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hx : Measurable x) (hz : Measurable z) (hR : Measurable R)
    {s : Set (Y × U × V)} (hs : MeasurableSet s) :
    (observed μ x z R).real s - (separate μ x z R).real s ≤ error μ x z R := by
  let P := condDistrib (fun a => (x a,z a)) R μ
  let Q := condDistrib x R μ ×ₖ condDistrib z R μ
  obtain ⟨hi,he⟩ := difference μ hx hz hR hs
  have ht := (Gap.Report.variation_test P Q).integrable (μ.map R)
  rw [he, error]
  simp only [Q, Kernel.prod_apply] at ht
  refine integral_mono hi (ht.div_const _) fun y => ?_
  simpa only [Q, Kernel.prod_apply] using event_le (P y) (Q y) (measurable_prodMk_left hs)

theorem witness (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hx : Measurable x) (hz : Measurable z) (hR : Measurable R) :
    ∃ s : Set (Y × U × V), MeasurableSet s ∧
      error μ x z R = (observed μ x z R).real s - (separate μ x z R).real s := by
  let P := condDistrib (fun a => (x a,z a)) R μ
  let Q := condDistrib x R μ ×ₖ condDistrib z R μ
  have hs := (Height.Variation.lower_measurable P Q).compl
  refine ⟨_, hs, ?_⟩
  rw [(difference μ hx hz hR hs).2, error]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change tvDist (P y) ((condDistrib x R μ y).prod (condDistrib z R μ y)) / 2 =
    (P y).real (Height.Variation.lower P Q y)ᶜ - (Q y).real (Height.Variation.lower P Q y)ᶜ
  have h := Height.Variation.hahn P Q y
  rw [← Kernel.prod_apply, show (condDistrib x R μ ×ₖ condDistrib z R μ) = Q from rfl,
    h.tvDist_eq,probReal_compl_eq_one_sub h.measurableSet,probReal_compl_eq_one_sub h.measurableSet]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band
end
