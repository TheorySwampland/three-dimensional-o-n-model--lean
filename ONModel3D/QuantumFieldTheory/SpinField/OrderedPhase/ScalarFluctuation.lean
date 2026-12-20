module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ScalarCovariance
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ScalarFluctuationBasic

/-! Summable truncated correlations force each one-component fluctuation
to vanish in mean square along the full filter of positive real scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 1)}

theorem scalar_second_le (ht : IsTranslationInvariant ν) (hs : Summable (truncated ν))
    (f : SpinTest 1) {R : Scale} (hR : 1 ≤ R.val) :
    (∫ σ, (fluctuation (magnetization ν) R σ f)^2 ∂ν.toMeasure) ≤
      (∑' z, |truncated ν z|) * sampleConstant * (sampleSeminorm 1 f)^2 * R.val⁻¹^2 := by
  apply le_of_tendsto' (tendsto_integral_atom_sq ν (magnetization ν) R f)
  intro S
  simp only [atom_scalar]
  refine (finite_scalar_second ht hs S (scalarSampleWeight R f)).trans ?_
  exact (mul_le_mul_of_nonneg_left (sum_scalarSampleWeight_sq_le hR f S)
    (tsum_nonneg fun z => abs_nonneg (truncated ν z))).trans_eq (by ring)

theorem tendsto_scalar_second (ht : IsTranslationInvariant ν) (hs : Summable (truncated ν))
    (f : SpinTest 1) :
    Tendsto (fun R : Scale => ∫ σ, (fluctuation (magnetization ν) R σ f)^2 ∂ν.toMeasure)
      atTop (𝓝 0) := by
  let C := (∑' z, |truncated ν z|) * sampleConstant * (sampleSeminorm 1 f)^2
  have hR : Tendsto (fun R : Scale => R.val⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_Ioi_atTop.mp tendsto_id)
  have h : Tendsto (fun R : Scale => C * R.val⁻¹^2) atTop (𝓝 0) := by
    simpa using (hR.pow 2).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (⟨1,zero_lt_one⟩ : Scale)] with R hR'
  exact scalar_second_le ht hs f hR'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
