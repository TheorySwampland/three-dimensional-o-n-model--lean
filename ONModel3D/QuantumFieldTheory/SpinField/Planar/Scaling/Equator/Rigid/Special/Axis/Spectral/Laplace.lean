module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Weight
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Ring

/-! # The Laplace integral and its finite moments -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

theorem laplace (hq : 0 < q) (hr : 0 < r) :
    (∫ x, Real.exp (-(r*x)) ∂weight q) = (1/r)^q * Real.Gamma q := by
  rw [integral_weight]
  exact Real.integral_rpow_mul_exp_neg_mul_Ioi hq hr

theorem exp_integrable (hq : 0 < q) (hr : 0 < r) :
    Integrable (fun x => Real.exp (-(r*x))) (weight q) := by
  by_contra hn
  have he := laplace hq hr
  rw [integral_undef hn] at he
  exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hr) q)
    (Real.Gamma_pos_of_pos hq)).ne he

theorem moment_integrable (hq : 0 < q) (hr : 0 < r) (k : ℕ) :
    Integrable (fun x => x^k * Real.exp (-(r*x))) (weight q) := by
  by_contra hn
  have hk : 0 < q + k := add_pos_of_pos_of_nonneg hq (Nat.cast_nonneg k)
  have he : (∫ x, x^k * Real.exp (-(r*x)) ∂weight q) =
      (1/r)^(q+k) * Real.Gamma (q+k) := by
    rw [integral_weight,← Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    dsimp only
    rw [smul_eq_mul,← mul_assoc,show q + k - 1 = q-1 + k by ring,
      Real.rpow_add (mem_Ioi.mp hx),Real.rpow_natCast]
  rw [integral_undef hn] at he
  exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hr) _)
    (Real.Gamma_pos_of_pos hk)).ne he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
