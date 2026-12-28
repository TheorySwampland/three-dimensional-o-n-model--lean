module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Metric

/-! Approximate one measurable level simultaneously under two
field laws. Their relative measure class is irrelevant here. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory
open scoped ENNReal

variable {I : Type*} {E : Set (I → ℝ)} {ε : ℝ}

theorem event_both (μ ν : Measure (I → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (he : MeasurableSet E) (hε : 0 < ε) :
    ∃ F : Decision I, F.cost (μ.restrict Eᶜ) (μ.restrict E) < ε ∧
      F.cost (ν.restrict Eᶜ) (ν.restrict E) < ε := by
  let ρ := (2 : ℝ≥0∞)⁻¹ • (μ + ν)
  have : IsProbabilityMeasure ρ := by
    constructor
    simp only [ρ,smul_apply,smul_eq_mul,add_apply,measure_univ,one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  obtain ⟨F,hF⟩ := Decision.event (μ := ρ) he (half_pos hε)
  let X := fun x => |E.indicator 1 x - F.read x|
  have hi (P : Measure (I → ℝ)) [IsProbabilityMeasure P] : Integrable X P :=
    (((integrable_const (1:ℝ)).indicator he).sub (F.first P)).abs
  have hn (P : Measure (I → ℝ)) : 0 ≤ ∫ x, X x ∂P := integral_nonneg fun _ => abs_nonneg _
  rw [event_distance F he] at hF
  change (∫ x, X x ∂(2 : ℝ≥0∞)⁻¹ • (μ + ν)) < ε/2 at hF
  rw [integral_smul_measure,integral_add_measure (hi μ) (hi ν),ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,smul_eq_mul] at hF
  refine ⟨F,?_⟩
  rw [event_distance F he,event_distance F he]
  change (∫ x, X x ∂μ) < ε ∧ (∫ x, X x ∂ν) < ε
  constructor <;> linarith only [hF,hn μ,hn ν]

theorem event_shortfall (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ] (F : Decision I)
    (E : Set (I → ℝ)) :
    |(∫ x in E, F.read x ∂μ) - μ.real E| ≤ F.cost (μ.restrict Eᶜ) (μ.restrict E) := by
  have hm : (∫ x in E, F.read x ∂μ) ≤ μ.real E := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using
      integral_mono (F.first (μ.restrict E)) (integrable_const (1:ℝ)) (fun x => (F.bound x).2)
  rw [abs_of_nonpos (sub_nonpos.mpr hm),neg_sub,Decision.cost,
    integral_sub (integrable_const _) (F.first _),setIntegral_const,smul_eq_mul,mul_one]
  exact le_add_of_nonneg_left (integral_nonneg fun x => (F.bound x).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
