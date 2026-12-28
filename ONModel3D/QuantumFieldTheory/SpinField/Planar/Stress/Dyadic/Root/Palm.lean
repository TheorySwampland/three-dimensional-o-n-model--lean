module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Definition
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Count the labels that fall in a lattice cell using counting measure.
The normalized law of a plan with such a label is its cell Palm law.
The normalizing factor is the mean number of labels in that cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory


variable {Ω I Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace Ξ]

def hits (S : Ω → Finset I) : Set (Ω × I) :=
  {p | p.2 ∈ S p.1}

def counted (μ : Measure Ω) (S : Ω → Finset I) : Measure (Ω × I) :=
  (μ.prod Measure.count).restrict (hits S)

/-- Recording a new plan from a counted pair has the specified Palm law.
It may discard the unobserved labels of the initial plan. -/
structure Palm (μ : Measure Ω) (S : Ω → Finset I) (ρ : ℝ)
    (π : ProbabilityMeasure Ξ) (record : Ω × I → Ξ) : Prop where
  measurable : MeasurableSet (hits S)
  positive : 0 < ρ
  law : MeasurePreserving record (counted μ S) (ENNReal.ofReal ρ • π.toMeasure)

variable [Countable I] [MeasurableSingletonClass I] {μ : Measure Ω}
    {S : Ω → Finset I} {ρ : ℝ} {π : ProbabilityMeasure Ξ} {record : Ω × I → Ξ}

theorem counted_mass (hs : MeasurableSet (hits S))
    (hc : Integrable (fun ω => ((S ω).card : ℝ)) μ) :
    counted μ S Set.univ = ENNReal.ofReal (∫ ω, ((S ω).card : ℝ) ∂μ) := by
  rw [counted, Measure.restrict_apply_univ, Measure.prod_apply hs,
    ofReal_integral_eq_lintegral_ofReal hc (.of_forall fun _ => Nat.cast_nonneg _)]
  refine lintegral_congr fun ω => ?_
  change Measure.count (S ω : Set I) = _
  simp [Measure.count_apply_finset]

theorem palm_exists (hs : MeasurableSet (hits S))
    (hc : Integrable (fun ω => ((S ω).card : ℝ)) μ)
    (hρ : 0 < ρ) (he : (∫ ω, ((S ω).card : ℝ) ∂μ) = ρ) :
    ∃ π : ProbabilityMeasure (Ω × I), Palm μ S ρ π id := by
  have h₀ := (ENNReal.ofReal_pos.mpr hρ).ne'
  have htop := ENNReal.ofReal_ne_top (r := ρ)
  let π : ProbabilityMeasure (Ω × I) :=
    ⟨(ENNReal.ofReal ρ)⁻¹ • counted μ S, by
      constructor
      rw [smul_apply, smul_eq_mul, counted_mass hs hc, he,
        ENNReal.inv_mul_cancel h₀ htop]⟩
  refine ⟨π, hs, hρ, measurable_id, ?_⟩
  change (counted μ S).map id = ENNReal.ofReal ρ • (ENNReal.ofReal ρ)⁻¹ • counted μ S
  rw [Measure.map_id, smul_smul, ENNReal.mul_inv_cancel h₀ htop, one_smul]

omit [Countable I] in
private theorem integral_count_cell (s : Finset I) (f : I → ℝ) :
    ∫ i in (s : Set I), f i ∂Measure.count = ∑ i ∈ s, f i := by
  have hf : IntegrableOn f (s : Set I) Measure.count := by
    rw [← (s : Set I).biUnion_of_singleton]
    simp [integrableOn_finset_iUnion]
  simp only [setIntegral_finset s hf, count_real_singleton, one_smul]

variable [SFinite μ]

theorem counted_integral (hs : MeasurableSet (hits S)) {F : Ω × I → ℝ}
    (hF : Integrable F (counted μ S)) :
    Integrable (fun ω => ∑ i ∈ S ω, F (ω,i)) μ ∧
      (∫ ω, ∑ i ∈ S ω, F (ω,i) ∂μ) = ∫ p, F p ∂counted μ S := by
  let G := (hits S).indicator F
  have hg : Integrable G (μ.prod Measure.count) := (integrable_indicator_iff hs).mpr hF
  have he (ω : Ω) : (∫ i, G (ω,i) ∂Measure.count) = ∑ i ∈ S ω, F (ω,i) := by
    change (∫ i, (S ω : Set I).indicator (fun i => F (ω,i)) i ∂Measure.count) = _
    rw [integral_indicator (S ω).measurableSet, integral_count_cell]
  have hi := hg.integral_prod_left
  simp_rw [he] at hi
  refine ⟨hi,?_⟩
  rw [counted, ← integral_indicator hs, integral_prod _ hg]
  exact integral_congr_ae (.of_forall fun ω => (he ω).symm)

theorem Palm.integral (h : Palm μ S ρ π record) {f : Ξ → ℝ} (hf : Integrable f π.toMeasure) :
    Integrable (fun ω => ∑ i ∈ S ω, f (record (ω,i))) μ ∧
      (∫ ω, ∑ i ∈ S ω, f (record (ω,i)) ∂μ) = ρ * ∫ p, f p ∂π.toMeasure := by
  have hi : Integrable f (ENNReal.ofReal ρ • π.toMeasure) :=
    hf.smul_measure ENNReal.ofReal_ne_top
  have hm := h.law.integrable_comp_of_integrable hi
  obtain ⟨hg,he⟩ := counted_integral h.measurable hm
  refine ⟨hg,he.trans ?_⟩
  have hmap : Integrable f ((counted μ S).map record) := by rwa [h.law.map_eq]
  change (∫ p, f (record p) ∂counted μ S) = _
  rw [← integral_map h.law.measurable.aemeasurable hmap.aestronglyMeasurable,
    h.law.map_eq, integral_smul_measure, ENNReal.toReal_ofReal h.positive.le, smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
