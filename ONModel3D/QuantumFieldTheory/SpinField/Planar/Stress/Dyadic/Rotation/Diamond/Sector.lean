module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Cayley
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The hyperbolic spectral inequality is the quarter-angle condition -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond

open Set Complex Filter
open scoped Topology

open Critical.Rotation (rightPlane)
variable {z w : ℂ} {ε : ℝ}

theorem sector_arg (hz : |z.im| < z.re) : |z.arg| < Real.pi / 4 := by
  have hr := (abs_nonneg z.im).trans_lt hz
  obtain ⟨hl,hu⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hr))
  have he : z.arg = Real.arctan (z.im / z.re) := by
    rw [← tan_arg, Real.arctan_tan hl hu]
  rw [he, ← Real.arctan_one, abs_lt, ← Real.arctan_neg,
    Real.arctan_lt_arctan_iff, Real.arctan_lt_arctan_iff, ← abs_lt,
    abs_div, abs_of_pos hr, div_lt_one hr]
  exact hz

theorem sector_identity (s t : ℝ) :
    (1 - Real.exp (-t))^2 - (2 * (Real.exp (-(t/2)) * Real.sin (s/2)))^2 =
      2 * Real.exp (-t) * (Real.cosh t + Real.cos s - 2) := by
  have h₁ : Real.exp (-(t/2))^2 = Real.exp (-t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h₂ : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [mul_pow, mul_pow, h₁, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.cosh_eq]
  linarith only [h₂]

theorem chart_sector (hz : z ∈ slit) (hc : Real.cosh z.im + Real.cos z.re < 2) :
    |(chart z).im| < (chart z).re := by
  have ht := mul_neg_of_pos_of_neg (mul_pos zero_lt_two (Real.exp_pos (-z.im)))
    (sub_neg.mpr hc)
  rw [← sector_identity] at ht
  have hd := normSq_pos.mpr (phase_ne hz)
  rw [chart_im,chart_re,abs_div,abs_of_pos hd,div_lt_div_iff_of_pos_right hd,phase_norm]
  refine abs_lt_of_sq_lt_sq ?_ (mul_pos zero_lt_two (phase_positive hz)).le
  rw [phase_im]
  exact sub_neg.mp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond
end
