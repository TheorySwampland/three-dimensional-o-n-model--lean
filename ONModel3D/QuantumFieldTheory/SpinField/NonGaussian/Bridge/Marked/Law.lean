module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Split
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Time
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Odd

/-! Occupation measure at arbitrary residual radii, normalized with
exactly the vacuum used in the sum over complete words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked

open MeasureTheory Filter
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) (q : I → ℝ) (a b : I)

def law : Measure (History I) :=
  (ENNReal.ofReal (vacuum g q))⁻¹ •
    (Walk.paths g a b (initial q)).withDensity (fun h => ENNReal.ofReal (vacuum g (h 0)))

theorem law_eval {f : History I → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ h, f h ∂law g q a b) =
      (∫⁻ h, ENNReal.ofReal (vacuum g (h 0)) * f h ∂Walk.paths g a b (initial q)) /
        ENNReal.ofReal (vacuum g q) := by
  rw [law,lintegral_smul_measure,smul_eq_mul,lintegral_withDensity_eq_lintegral_mul _
    (f := fun h : History I => ENNReal.ofReal (vacuum g (h 0)))
    (((continuous_vacuum g).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal)
    hf,div_eq_mul_inv,mul_comm]
  rfl

theorem law_total {f : (I → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    total g q a b f = ∫⁻ h, f (h 0) ∂law g q a b := by
  rw [total,read_sum _ _ _ _ hf,law_eval g q a b (f := fun h => f (h 0)) (hf.comp (measurable_pi_apply 0))]
  rfl

variable {q}

theorem law_mass (hq : 0 ≤ q) : law g q a b Set.univ = ENNReal.ofReal (response g q a b) := by
  have h := total_one g hq a b
  rw [law_total _ _ _ _ (show Measurable (1 : (I → ℝ) → ℝ≥0∞) from measurable_const)] at h
  simpa using h

theorem law_finite (hq : 0 ≤ q) : IsFiniteMeasure (law g q a b) :=
  ⟨by rw [law_mass _ _ _ hq]; exact ENNReal.ofReal_lt_top⟩

theorem law_real (hq : 0 ≤ q) : (law g q a b).real Set.univ = response g q a b := by
  rw [Measure.real_def,law_mass g a b hq,ENNReal.toReal_ofReal (response_nonneg _ _ _ _)]

theorem law_bound (hq : 0 ≤ q) : ∀ᵐ h ∂law g q a b, 0 ≤ h 0 ∧ h 0 ≤ q := by
  unfold law
  apply Measure.ae_smul_measure
  exact (Walk.paths_bound g a b (h := initial q) hq).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

theorem law_read {f : History I → ℝ} (hf : Measurable f) (hn : ∀ h, 0 ≤ f h) :
    (∫ h, f h ∂law g q a b) =
      (∫⁻ h, ENNReal.ofReal (vacuum g (h 0) * f h) ∂Walk.paths g a b (initial q)).toReal /
        vacuum g q := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hf.aestronglyMeasurable,
    law_eval _ _ _ _ hf.ennreal_ofReal,ENNReal.toReal_div,
    ENNReal.toReal_ofReal (vacuum_pos _ _).le]
  simp only [ENNReal.ofReal_mul (vacuum_pos _ _).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked
end
