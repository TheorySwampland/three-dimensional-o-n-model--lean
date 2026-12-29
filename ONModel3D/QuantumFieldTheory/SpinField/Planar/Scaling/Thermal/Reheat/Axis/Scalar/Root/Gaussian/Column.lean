module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Payment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Approx

/-! Each fixed column has an ordinary second-moment bound and a
fourth-moment bound after the thermal Gibbs projection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram

theorem square_eq {μ : Measure (SpinConfiguration 2)} {W : SpinConfiguration 2 → ℝ}
    (hw : Continuous W) : lpNorm W 2 μ ^ 2 = ∫ σ, (W σ)^2 ∂μ :=
  Gaussian.norm_two_sq hw

theorem column_continuous (d : Design) (b : Length.Band) (a : Spacing)
    (j : ℕ) (i t : Fin 3) : Continuous (d.column b a j i t) :=
  continuous_const.mul (d.step_test b a j i t).continuous

theorem column_moments (d : Design) {a : ℕ → Spacing} (ha : Vanishing a) (j : ℕ) :
    ∀ᶠ k in atTop, ∀ (b : Length.Band) (i t : Fin 3),
      lpNorm (d.column b (a k) j i t) 2 (XY.freeState b).toMeasure ≤ d.stepPrice j ∧
      (∫ σ, Forecast.prediction b (a k) (d.column b (a k) j i t) σ ^ 4
        ∂(XY.freeState b).toMeasure) ≤ d.stepPrice j ^ 4 := by
  filter_upwards [d.step_bound ha j] with k hk b i t
  let s := a k
  let μ := (XY.freeState b).toMeasure
  let W := d.step b s j i t
  have hW : Continuous W := (d.step_test b s j i t).continuous
  have hW₄ : MemLp W 4 μ := hW.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hp : eLpNorm W 2 μ ≤ eLpNorm W 4 μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have hnorm : lpNorm W 2 μ ≤ lpNorm W 4 μ :=
    ENNReal.toReal_mono hW₄.eLpNorm_ne_top hp
  constructor
  · change lpNorm ((s.val^3)⁻¹ • W) 2 μ ≤ d.stepPrice j
    have hs : 0 ≤ (s.val^3)⁻¹ := inv_nonneg.mpr (pow_nonneg s.property.le 3)
    rw [lpNorm_const_smul,show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
      Real.norm_eq_abs,abs_of_nonneg hs]
    refine (mul_le_mul_of_nonneg_left (hnorm.trans (hk b i t)) hs).trans_eq ?_
    rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 3 s.property.ne'),one_mul]
  · exact (forecast_bound_lpNorm b s hW
      ((project_lp b (Forecast.domain s) hW).trans (hk b i t))).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
