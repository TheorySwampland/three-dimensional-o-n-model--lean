module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Odd.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Even
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The bound for the odd frequency primitive away from the real axis -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Complex Set

theorem rise_bound (z : ℂ) : ‖rise z‖ ≤ (mass+1)*Real.exp (3*|z.im|) := by
  let a := |z.im|
  let S : Set ℂ := {w : ℂ | -a ≤ w.im} ∩ {w : ℂ | w.im ≤ a}
  have ha : 0 ≤ a := abs_nonneg _
  have hc : Convex ℝ S := (convex_halfSpace_ge Complex.imCLM.isLinear (-a)).inter
    (convex_halfSpace_le Complex.imCLM.isLinear a)
  have hx : (z.re : ℂ) ∈ S := by
    change -a ≤ (z.re : ℂ).im ∧ (z.re : ℂ).im ≤ a
    rw [ofReal_im]
    exact ⟨neg_nonpos.mpr ha,ha⟩
  have hz : z ∈ S := by
    change -a ≤ z.im ∧ z.im ≤ a
    exact ⟨neg_abs_le _,le_abs_self _⟩
  have hd (w : ℂ) (hw : w ∈ S) : ‖deriv rise w‖ ≤ Real.exp (2*a) := by
    rw [(rise_deriv w).deriv]
    exact (peak_bound w).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mpr hw) zero_le_two))
  have hn : ‖z - (z.re : ℂ)‖ = a := by
    have he : z - (z.re : ℂ) = (z.im : ℂ)*I := by
      apply Complex.ext
      · simp [Complex.mul_re]
      · simp [Complex.mul_im]
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_I,mul_one]
  have hsub := Convex.norm_image_sub_le_of_norm_deriv_le (fun w _ => rise_entire w) hd hc hx hz
  rw [hn] at hsub
  have he : a ≤ Real.exp a := by linarith only [Real.add_one_le_exp a]
  calc
    ‖rise z‖ ≤ ‖rise z - rise (z.re : ℂ)‖ + ‖rise (z.re : ℂ)‖ := norm_le_norm_sub_add _ _
    _ ≤ Real.exp (2*a)*a + mass := add_le_add hsub (rise_real_bound z.re)
    _ ≤ Real.exp (2*a)*Real.exp a + mass*Real.exp (3*a) := add_le_add
      (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
      (le_mul_of_one_le_right mass_pos.le (Real.one_le_exp (mul_nonneg (by positivity) ha)))
    _ = (mass+1)*Real.exp (3*|z.im|) := by
      rw [← Real.exp_add,show 2*a+a = 3*a by ring]
      change _ = (mass+1)*Real.exp (3*a)
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
