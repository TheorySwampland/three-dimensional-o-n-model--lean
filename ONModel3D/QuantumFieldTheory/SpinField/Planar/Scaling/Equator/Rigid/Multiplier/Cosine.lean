module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Multiplier.Project
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For a real polynomial on the disk, the two edge means cancel
after subtracting the affine part on the diameter. This calculation
uses no boundary principal values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open Set MeasureTheory Complex Polynomial
open scoped Real

private theorem sine_moment (n : ℕ) :
    (∫ t in (0 : ℝ)..π, Real.sin (↑(n + 1) * t)) = ∫ u in (-1 : ℝ)..1, u ^ n := by
  rw [intervalIntegral.integral_comp_mul_left _ (by positivity : (↑(n+1) : ℝ) ≠ 0), integral_sin,
    Real.cos_nat_mul_pi, mul_zero, Real.cos_zero, integral_pow, one_pow, smul_eq_mul,
    Nat.cast_add, Nat.cast_one, div_eq_inv_mul]

theorem rim_cosine (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) π) :
    ((rim ((1 - Real.cos t) / 2)) ^ n).re = Real.cos (n * t) := by
  rw [rim_angle ht, ← Complex.exp_natCast_mul, show (n : ℂ) * (((-t : ℝ) : ℂ) * I) =
      ((-(n * t) : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_re, Real.cos_neg]

theorem projection_monomial (n : ℕ) :
    (∫ r in Ioo (0 : ℝ) 1, (rim r ^ (n + 2)).re) =
      -(∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) / 4 * u ^ n) := by
  have hc : Continuous (fun r => (rim r ^ (n + 2)).re) :=
    continuous_re.comp (continuous_rim.pow _)
  have he : (∫ r in Ioo (0 : ℝ) 1, (rim r ^ (n + 2)).re) =
      ∫ t in (0 : ℝ)..π, (Real.sin (↑(n + 2 + 1) * t) - Real.sin (↑(n + 1) * t)) / 4 := by
    rw [angle_substitution hc]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le Real.pi_pos.le] at ht
    dsimp only
    rw [rim_cosine _ ht,
      show (↑(n+2+1) : ℝ) * t = ↑(n+2) * t + t by push_cast; ring,
      show (↑(n+1) : ℝ) * t = ↑(n+2) * t - t by push_cast; ring,
      Real.sin_add, Real.sin_sub]
    ring
  have hb (u : ℝ) : (1 - u ^ 2) / 4 * u ^ n = (u ^ n - u ^ (n + 2)) / 4 := by
    rw [pow_add]
    ring
  have hp (m : ℕ) : IntervalIntegrable (fun u : ℝ => u ^ m) volume (-1) 1 :=
    (continuous_id.pow m).intervalIntegrable _ _
  have hs (m : ℕ) : IntervalIntegrable (fun t => Real.sin (m * t)) volume 0 π :=
    (show Continuous (fun t => Real.sin (m * t)) by fun_prop).intervalIntegrable _ _
  rw [he, intervalIntegral.integral_div, intervalIntegral.integral_sub (hs _) (hs _),
    sine_moment, sine_moment, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp_rw [hb]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hp _) (hp _)]
  ring

def source (p : ℝ[X]) (r : ℝ) := ((rim r) ^ 2 * aeval (rim r) p).re

def baseWeight (u : ℝ) := (1 - u ^ 2) / 4

theorem source_continuous (p : ℝ[X]) : Continuous (source p) :=
  continuous_re.comp ((continuous_rim.pow 2).mul (p.continuous_aeval.comp continuous_rim))

theorem baseWeight_continuous : Continuous baseWeight := by unfold baseWeight; fun_prop

theorem projection_real (p : ℝ[X]) :
    (∫ r in Ioo (0 : ℝ) 1, source p r) =
      -(∫ u in Ioo (-1 : ℝ) 1, baseWeight u * p.eval u) := by
  have hr (p : ℝ[X]) : IntegrableOn (source p) (Ioo 0 1) :=
    (source_continuous p).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hb (p : ℝ[X]) : IntegrableOn (fun u => baseWeight u * p.eval u) (Ioo (-1) 1) :=
    (baseWeight_continuous.mul p.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he (r : ℝ) : source (p + q) r = source p r + source q r := by
      simp only [source, map_add, mul_add, add_re]
    simp only [he, eval_add, mul_add, integral_add (hr p) (hr q), integral_add (hb p) (hb q),
      hp, hq, neg_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    have he (r : ℝ) : source (C a * X ^ n) r = a * (rim r ^ (n + 2)).re := by
      rw [source, map_mul, aeval_C, aeval_X_pow, Complex.coe_algebraMap, pow_add,
        show (rim r) ^ 2 * ((a : ℂ) * (rim r) ^ n) = (a : ℂ) * (rim r ^ n * rim r ^ 2) by ring,
        mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    simp only [he, integral_const_mul, projection_monomial, eval_mul, eval_C, eval_pow, eval_X,
      mul_left_comm (baseWeight _) a, mul_neg]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
