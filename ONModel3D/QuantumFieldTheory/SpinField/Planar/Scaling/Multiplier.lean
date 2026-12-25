module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Fluctuation
import UniqueCFT.Limit.Transport

/-! Change a deterministic field multiplier along the original mesh.
The same multiplier acts on both components and every mixed moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Filter MeasureTheory
open scoped Topology

theorem integrable_map_smul (μ : FieldLaw 2) (c : ℝ) {n : ℕ} (f : Fin n → SpinTest 2)
    (hi : Integrable (fun ω : Field 2 => ∏ i, ω (f i)) μ.toMeasure) :
    Integrable (fun ω : Field 2 => ∏ i, ω (f i)) (μ.map (fun ω => c • ω)).toMeasure := by
  rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure
    (OrderedPhase.continuous_product f).aestronglyMeasurable
    (continuous_const_smul c).measurable.aemeasurable]
  simp only [Function.comp_def, smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
  exact hi.const_mul _

theorem mixedMoment_map_smul (μ : FieldLaw 2) (c : ℝ) {n : ℕ} (f : Fin n → SpinTest 2) :
    mixedMoment (μ.map (fun ω => c • ω)) f = c ^ n * mixedMoment μ f := by
  rw [mixedMoment, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_const_smul c).measurable.aemeasurable
    (OrderedPhase.continuous_product f).aestronglyMeasurable]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const,
    integral_const_mul, mixedMoment]

/-- Joint continuity of scalar multiplication on the strong dual permits
the multiplier and the probability law to vary together. -/
theorem tendsto_map_smul {laws : ℕ → FieldLaw 2} {μ : FieldLaw 2} {s : ℕ → ℝ} {c : ℝ}
    (hw : Tendsto laws atTop (𝓝 μ)) (hs : Tendsto s atTop (𝓝 c)) :
    Tendsto (fun j => (laws j).map (fun ω => s j • ω)) atTop
      (𝓝 (μ.map (fun ω => c • ω))) :=
  UniqueCFT.tendsto_map_joint (T := fun (ω : Field 2) (r : ℝ) => r • ω) hw hs
    (continuous_snd.smul continuous_fst)

/-- A converging multiplier preserves weak convergence and all mixed moments,
including integrability at every index of the original sequence. -/
theorem fieldLimit_map_smul {laws : ℕ → FieldLaw 2} {μ : FieldLaw 2} {s : ℕ → ℝ} {c : ℝ}
    (hw : HasFieldLimit atTop laws μ) (hs : Tendsto s atTop (𝓝 c)) :
    HasFieldLimit atTop (fun j => (laws j).map (fun ω => s j • ω))
      (μ.map (fun ω => c • ω)) := by
  refine ⟨tendsto_map_smul hw.1 hs, fun n f => ?_⟩
  obtain ⟨hi, hj, ht⟩ := hw.2 n f
  refine ⟨integrable_map_smul μ c f hi, fun j => integrable_map_smul _ _ f (hj j), ?_⟩
  simpa only [mixedMoment_map_smul] using (hs.pow n).mul ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
end
