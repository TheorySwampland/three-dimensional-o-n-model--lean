module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Both

/-! Approximate an event simultaneously in the vacuum and in both
marginals of a second magnetic law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory
open scoped ENNReal

variable {I Ω : Type*} [MeasurableSpace Ω] {E : Set (I → ℝ)} {ε : ℝ}

theorem event_three (μ ν ρ : Measure (I → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (he : MeasurableSet E) (hε : 0 < ε) :
    ∃ F : Decision I, F.cost (μ.restrict Eᶜ) (μ.restrict E) < ε ∧
      F.cost (ν.restrict Eᶜ) (ν.restrict E) < ε ∧
      F.cost (ρ.restrict Eᶜ) (ρ.restrict E) < ε := by
  let M := (2 : ℝ≥0∞)⁻¹ • (ν + ρ)
  have : IsProbabilityMeasure M := by
    constructor
    simp only [M,smul_apply,smul_eq_mul,add_apply,measure_univ,one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  obtain ⟨F,hF,hF'⟩ := event_both μ M he (half_pos hε)
  let X := fun x => |E.indicator 1 x - F.read x|
  have hi (P : Measure (I → ℝ)) [IsProbabilityMeasure P] : Integrable X P :=
    (((integrable_const (1:ℝ)).indicator he).sub (F.first P)).abs
  have hn (P : Measure (I → ℝ)) : 0 ≤ ∫ x, X x ∂P := integral_nonneg fun _ => abs_nonneg _
  rw [event_distance F he] at hF'
  change (∫ x, X x ∂(2 : ℝ≥0∞)⁻¹ • (ν + ρ)) < ε/2 at hF'
  rw [integral_smul_measure,integral_add_measure (hi ν) (hi ρ),ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,smul_eq_mul] at hF'
  refine ⟨F,hF.trans (half_lt_self hε),?_⟩
  rw [event_distance F he,event_distance F he]
  change (∫ x, X x ∂ν) < ε ∧ (∫ x, X x ∂ρ) < ε
  constructor <;> linarith only [hF',hn ν,hn ρ]

theorem map_distance (μ : ProbabilityMeasure Ω) (F : Decision I)
    {r : Ω → I → ℝ} (hr : Measurable r) (he : MeasurableSet E) :
    F.cost ((μ.map r).toMeasure.restrict Eᶜ) ((μ.map r).toMeasure.restrict E) =
      ∫ x, |E.indicator 1 (r x) - F.read (r x)| ∂μ.toMeasure := by
  rw [event_distance F he,ProbabilityMeasure.toMeasure_map,
    integral_map (f := fun x => |E.indicator 1 x - F.read x|) hr.aemeasurable
      (((measurable_const (a := (1:ℝ))).indicator he).sub F.measurable).abs.aestronglyMeasurable]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
