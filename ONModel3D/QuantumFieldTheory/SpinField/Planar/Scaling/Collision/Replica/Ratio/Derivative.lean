module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Partition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The derivative of an angular Fourier coefficient along a finite
line of couplings. Differentiating the numerator inserts a second
cosine. Differentiating the denominator subtracts the direct product. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Ratio

open MeasureTheory StatisticalMechanics.PhaseDiagram XY
open XY.Current (cosineProduct)

variable {I E : Type} [Fintype I] [Fintype E]
    (q : E → Charge I) (A d : E → ℝ) (p : Charge I)

private theorem coefficient_deriv (t : ℝ) :
    HasDerivAt (fun s => coefficient q (decrease A d s) p)
      (∫ x, tiltExponent q d 1 x * (re (p x) * angleWeight q (decrease A d t) 1 x)
        ∂product I) t := by
  simp only [coefficient,angleWeight_decrease,← mul_assoc (re (p _))]
  exact Laplace.hasDerivAt_integral (product I)
    ⟨fun x => re (p x) * angleWeight q A 1 x,
      (continuous_re.comp (map_continuous p)).mul (continuous_angleWeight q A 1)⟩
    (tiltExponent q d 1) t

private theorem coefficient_slope :
    (∫ x, tiltExponent q d 1 x * (re (p x) * angleWeight q A 1 x) ∂product I) /
      partition q A 1 = -∑ e, d e * cosineProduct q A p (q e) := by
  have hc := continuous_re.comp (map_continuous p)
  have hi (e : E) : Integrable (fun x => d e *
      (re (p x) * re (q e x) * angleWeight q A 1 x)) (product I) :=
    (((hc.mul (continuous_re.comp (map_continuous (q e)))).mul
      (continuous_angleWeight q A 1)).integrable_of_hasCompactSupport
        (.of_compactSpace _)).const_mul _
  have he (x : I → Circle) :
      tiltExponent q d 1 x * (re (p x) * angleWeight q A 1 x) =
        -∑ e, d e * (re (p x) * re (q e x) * angleWeight q A 1 x) := by
    simp only [tiltExponent_apply, Pi.one_apply, mul_one, neg_mul, Finset.sum_mul]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
  simp only [he, integral_neg, integral_finsetSum _ (fun e _ => hi e), neg_div, Finset.sum_div,
    integral_const_mul, cosineProduct, angleAverage, mul_div_assoc]

theorem fourier_deriv (t : ℝ) :
    HasDerivAt (fun s => fourier q (decrease A d s) p)
      (-∑ e, d e * (cosineProduct q (decrease A d t) p (q e) -
        fourier q (decrease A d t) p * fourier q (decrease A d t) (q e))) t := by
  have hp := (partition_pos q (decrease A d t) 1).ne'
  have h := (coefficient_deriv q A d p t).fun_div (partition_deriv q A d 1 t) hp
  rw [sq,sub_div,mul_div_mul_right _ _ hp,← div_mul_div_comm,coefficient_slope,
    integral_tiltExponent] at h
  simp only [Pi.one_apply,← fourier_eq,mul_neg,Finset.mul_sum,neg_sub_neg] at h
  simp only [mul_sub,Finset.sum_sub_distrib,neg_sub,mul_left_comm (d _)]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Ratio
