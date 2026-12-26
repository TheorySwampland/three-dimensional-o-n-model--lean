module

public import ONModel3D.StatisticalMechanics.Cylinder.Bias.Rotation

/-! Uniform comparison for bounded rotation-invariant tests of the zero-field torus and the tilted torus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Bias

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (total fieldLaw fieldFactor fieldFactor_pos)
open Shape (Phi Phi_pos radialError)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
  {β h m ρ C : ℝ} {F : PeriodicConfig N T → ℝ}

theorem integrable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) : Integrable f ν :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hb)

theorem Invariant.compare (hi : Invariant F) (hf : Measurable F) (hb : ∀ σ, ‖F σ‖ ≤ C)
    (hc : 0 ≤ C) (β : ℝ) (q : Site →+ T) (h : ℝ) (hm : 0 < m) :
    |(∫ σ, F σ ∂(fieldLaw β q (0 : Fin N) h).toMeasure) -
        ∫ σ, F σ ∂(torusLaw N β q).toMeasure| ≤
      C * (2 * (|h * Fintype.card T| / m *
        (radialError (fieldLaw β q (0 : Fin N) h).toMeasure m +
          radialError (torusLaw N β q).toMeasure m))) := by
  let ν := (torusLaw N β q).toMeasure
  have hw := FixedCenter.Large.Charge.integrable_of_continuous ν (continuous_weight N β q h)
  have hw' : Integrable (fun σ => weight N β q h σ - 1) ν :=
    hw.sub (integrable_const (1 : ℝ))
  rw [hi.field hf hb, ← Real.norm_eq_abs, ← integral_sub
    (hw.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hb)) (integrable ν hf hb)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost N β q h hm) hc)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hw'.abs.const_mul C) (ae_of_all _ fun σ => ?_)
  rw [← mul_sub_one, norm_mul, Real.norm_eq_abs (weight _ _ _ _ _ - 1)]
  exact mul_le_mul_of_nonneg_right (hb σ) (abs_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Bias
end
