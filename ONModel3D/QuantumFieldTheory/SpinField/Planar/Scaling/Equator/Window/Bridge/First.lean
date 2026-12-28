module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Data
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Average

/-! Absolute, coordinatewise ordinary-bridge comparison for
true pinned spins and any number of independent Gaussian readings.
The strength of each table is arbitrary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
open StatisticalMechanics.FixedCenter.Five
variable {K : Type} [Fintype K]
namespace Channel

variable (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    (ξ : I → Spin 2)
    (y : K → ℝ)

private theorem first_bound {i j : Fin 2} {a b : I} (ha : a ∉ S) (hb : b ∉ S) :
    2 * A.moment g S i j a b 1 ≤ (misses g S a b).toReal := by
  let F (ξ : I → Spin 2) (y : K → ℝ) := |2 * (A.tilt g S ξ y).covariance i j a b|
  have he (ξ) (y) : 2 * (|A.cov g S ξ y i j a b| ^ 1 * (A.tilt g S ξ y).mass 1) = F ξ y := by
    unfold F
    rw [pow_one, ← A.cov_eq g S ξ y i j ha hb, abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num),
      abs_of_pos ((A.tilt g S ξ y).mass_pos 1)]
  have hu : 2 * A.moment g S i j a b 1 =
      (∫ ξ, ∫ y, F ξ y ∂volume ∂LeeYang.prior I 2) / vacuum g 1 := by
    rw [A.moment_eq, ← mul_div_assoc]
    simp only [← integral_const_mul,he]
  rw [hu, ← ENNReal.ofReal_le_iff_le_toReal (finite g S a b).2,
    ENNReal.ofReal_div_of_pos (vacuum_pos g 1)]
  refine le_trans (ENNReal.div_le_div_right ?_ _) (A.average_covariance g S i j ha hb)
  by_cases hv : Integrable (fun ξ => ∫ y, F ξ y) (LeeYang.prior I 2)
  · rw [ofReal_integral_eq_lintegral_ofReal hv
      (ae_of_all _ fun ξ => integral_nonneg fun _ => abs_nonneg _)]
    refine lintegral_mono fun ξ => ?_
    by_cases hw : Integrable (F ξ)
    · exact (ofReal_integral_eq_lintegral_ofReal hw
        (ae_of_all _ fun _ => abs_nonneg _)).le
    rw [integral_undef hw, ENNReal.ofReal_zero]
    exact zero_le
  rw [integral_undef hv, ENNReal.ofReal_zero]
  exact zero_le

/-- Average over the actual pinned-spin law followed by the
corresponding report law. Both the repeated-site and the pinned
endpoint cases are allowed. -/
theorem first (i j : Fin 2) (a b : I) :
    2 * A.moment g S i j a b 1 ≤ (misses g S a b).toReal := by
  by_cases h : a ∈ S ∨ b ∈ S
  · simp only [moment, A.cov_zero g S _ _ i j h, abs_zero, pow_one, integral_zero, mul_zero]
    exact ENNReal.toReal_nonneg
  exact A.first_bound g S (not_or.mp h).1 (not_or.mp h).2

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
