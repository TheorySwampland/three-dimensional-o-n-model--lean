module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.LocalWeight

/-! Two linear tests for a strict one-sided covariance violation. A
common centering constant works before and after localization because
the second observable is bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory

variable {Ω : Type} {D E Y W : Ω → ℝ} {m C B : ℝ}

def covTest (D E Y : Ω → ℝ) (m C B : ℝ) (x : Ω) : ℝ :=
  D x * E x - m * E x - C * Y x + B * (D x - m)

theorem continuous_covTest [TopologicalSpace Ω] (hD : Continuous D) (hE : Continuous E)
    (hY : Continuous Y) (m C B : ℝ) : Continuous (covTest D E Y m C B) := by
  unfold covTest
  fun_prop

variable [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]

theorem integral_covTest (hW : Continuous W) (hD : Continuous D) (hE : Continuous E)
    (hY : Continuous Y) (m C B : ℝ) :
    (∫ x, covTest D E Y m C B x * W x ∂μ) =
      (∫ x, D x * E x * W x ∂μ) - m * (∫ x, E x * W x ∂μ) -
        C * (∫ x, Y x * W x ∂μ) + B * ((∫ x, D x * W x ∂μ) - m * (∫ x, W x ∂μ)) := by
  have hi {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [covTest,add_mul,sub_mul,mul_assoc]
  rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),integral_const_mul,
    integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    integral_const_mul,integral_const_mul,integral_const_mul]

theorem integral_bound (hW : Continuous W) (hw : ∀ x, 0 ≤ W x) (hE : Continuous E)
    (h : ∀ x, |E x| ≤ B) :
    |∫ x, E x * W x ∂μ| ≤ B * (∫ x, W x ∂μ) := by
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans <| integral_mono
    ((hE.mul hW).abs.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hW.const_mul B).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro x
  change |E x * W x| ≤ B * W x
  rw [abs_mul,abs_of_nonneg (hw x)]
  exact mul_le_mul_of_nonneg_right (h x) (hw x)

theorem no_cov_violation {X P Q Y Z : ℝ} (hz : 0 < Z) (hq : |Q| ≤ B * Z)
    (hc : X * Z - P * Q ≤ C * Y * Z)
    (hp : 0 < X - m * Q - C * Y + B * (P - m * Z))
    (hn : 0 < X - m * Q - C * Y + -B * (P - m * Z)) : False := by
  rcases le_total 0 (P-m*Z) with h|h
  · have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hq).2 h
    linarith only [h1,hc,mul_pos hn hz]
  · have h1 := mul_le_mul_of_nonpos_right (abs_le.mp hq).1 h
    linarith only [h1,hc,mul_pos hp hz]

theorem no_covTest (hW : Continuous W) (hw : ∀ x, 0 ≤ W x) (hD : Continuous D)
    (hE : Continuous E) (hY : Continuous Y) (h : ∀ x, |E x| ≤ B) (hz : 0 < ∫ x, W x ∂μ)
    (hc : (∫ x, D x * E x * W x ∂μ) * (∫ x, W x ∂μ) -
      (∫ x, D x * W x ∂μ) * (∫ x, E x * W x ∂μ) ≤
      C * (∫ x, Y x * W x ∂μ) * (∫ x, W x ∂μ))
    (hp : 0 < ∫ x, covTest D E Y m C B x * W x ∂μ)
    (hn : 0 < ∫ x, covTest D E Y m C (-B) x * W x ∂μ) : False := by
  rw [integral_covTest μ hW hD hE hY] at hp hn
  exact no_cov_violation hz (integral_bound μ hW hw hE h) hc hp hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
