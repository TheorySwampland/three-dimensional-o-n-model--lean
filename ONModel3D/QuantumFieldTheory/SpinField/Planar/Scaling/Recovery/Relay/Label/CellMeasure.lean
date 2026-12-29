module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Resample

/-! Conditional marginal laws for the finite letters of a box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open MeasureTheory
open Recovery.Block.Variation (cell)

variable {Ω I : Type} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → I}

def cellMeasure (μ : Measure Ω) (u : Ω → I) (k : I) : Measure Ω :=
  if μ (cell u k) = 0 then μ else (μ (cell u k))⁻¹ • μ.restrict (cell u k)

instance (k : I) : IsProbabilityMeasure (cellMeasure μ u k) := by
  constructor
  by_cases hk : μ (cell u k) = 0
  · simp [cellMeasure,hk]
  rw [cellMeasure,ite_eq_right hk,smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel hk (measure_ne_top _ _)

theorem averageAt_eq_integral {F : Ω × Ω → ℝ} (k : I) (y : Ω) :
    averageAt μ u F k y = ∫ x, F (x,y) ∂cellMeasure (m := m) μ u k := by
  by_cases hk : μ (cell u k) = 0
  · simp [averageAt,cellMeasure,hk,measureReal_def]
  have hn : μ.real (cell u k) ≠ 0 :=
    (ENNReal.toReal_pos hk (measure_ne_top _ _)).ne'
  rw [cellMeasure,ite_eq_right hk,averageAt,ite_eq_right hn,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul,measureReal_def]

variable {Ξ : Type} [MeasurableSpace Ξ]

theorem measurable_cellIntegral {F : Ω × Ξ → ℝ} (hA : A ≤ m)
    (hF : Measurable[A.prod inferInstance] F) (k : I) :
    Measurable (fun y => ∫ x, F (x,y) ∂cellMeasure (m := m) μ u k) :=
  ((hF.mono (MeasurableSpace.prod_mono hA le_rfl) le_rfl).stronglyMeasurable.integral_prod_left'
    (μ := cellMeasure (m := m) μ u k)).measurable

theorem cellIntegral_bound {F : Ω → ℝ} (hF : ∀ x, |F x| ≤ 1) (k : I) :
    |∫ x, F x ∂cellMeasure (m := m) μ u k| ≤ 1 :=
  abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _)
      (.of_forall hF)).trans_eq (by simp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
